"""E-40. Online stream, controlled replays, process restarts and closed-loop transfer."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack
from dataclasses import dataclass
from hashlib import sha256
import io
import json
from pathlib import Path
from random import Random
import shutil
import subprocess
import sys
import tarfile
import tempfile

if __package__:
    from . import effects, world
    from .stream import Session
else:
    import effects, world
    from stream import Session

HERE = Path(__file__).resolve().parent
MATH = HERE.parents[2]
ROOT = MATH.parent
NERVA = ROOT / "NERVA"
SOURCE = NERVA / "examples/continual"
BASE = "e6da31c253fb6c6b8f4dffd0243071f2ced72299"
SEEDS = world.SEEDS
ARMS = ("full", "no_audit", "ungated", "no_consolidation", "random_budget")
# Each block presents each eligible room once in a new order.
PHASES = (("initial", 32), ("new_pairs", 16), ("outage", 16), ("ambiguous", 8),
          ("outlier", 14), ("sender", 48), ("motor", 48), ("return", 64))
WAVE = ("sender", "motor", "return", "outage")
CYCLES = 8


def save(path, value):
    path.write_text(json.dumps(value, indent=2, allow_nan=False) + "\n")


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def build(work):
    # Keep unrelated local framework edits out of the reference measurement.
    data = subprocess.check_output(
        ["git", "archive", BASE, "Cargo.toml", "Cargo.lock", "src", "examples"], cwd=NERVA)
    with tarfile.open(fileobj=io.BytesIO(data)) as archive:
        archive.extractall(work, filter="data")
    shutil.copytree(SOURCE, work / "examples/continual")
    sys.path.insert(0, str(HERE.parent))
    from run_active_scaling import build as build_rust
    return build_rust(work, "continual", "--features", "checkpoint")


@dataclass(frozen=True)
class Sample:
    symbols: tuple
    room: int
    new: bool
    stable: bool
    color: int
    port: int


def schedule(seed, cycles):
    beacons, colors, _ = world.layout(seed)
    # First two rooms of each color are initially visible. The final room
    # per color keeps its assignment even during sender drift.
    ranks = [colors[:i].count(c) for i, c in enumerate(colors)]
    rng = Random(400_000 + seed)
    phases = [(name, name, blocks) for name, blocks in PHASES]
    phases.extend((f"{i:02d}-{name}", name, 64) for i in range(cycles) for name in WAVE)
    for key, name, blocks in phases:
        rooms = [i for i in range(16) if name != "initial" or ranks[i] < 2]
        for epoch in range(blocks):
            rows = []
            for room in rng.sample(rooms, len(rooms)):
                changed = name in ("sender", "motor") and ranks[room] < 3
                color = colors[room] ^ (2 if changed else 0)
                port = world.forward_port(color, name == "motor")
                prefix = rng.choices(range(4), k=rng.randrange(11))
                rows.append(Sample(tuple(prefix + beacons[room]), room, ranks[room] >= 2,
                                   ranks[room] == 3, 1 << color, port))
            yield key, name, epoch, rows


def observation(name, sample, request, seen):
    if not request or name == "outage":
        return 0, 0
    if name == "new_pairs":
        return sample.color, 0
    if name == "ambiguous":
        return 15, 3
    if name == "outlier" and sample.room not in seen:
        seen.add(sample.room)
        # One false intermediate report per queried room. Motor reference stays true.
        return 1 << ((sample.color.bit_length() - 1) ^ 2), sample.port
    return sample.color, sample.port


def block(agent, name, rows, arm, replay, rng, seen, tape):
    stats = Counter()
    budget = set()
    if arm == "random_budget":
        # Permute the full network's requests *within* each block. This is
        # an offline matched-count comparison, not another deployable agent.
        budget = set(rng.sample(range(len(rows)), sum(c != 0 for c, m in replay)))
    for i, row in enumerate(rows):
        p = agent.predict(row.symbols)
        if p["motor"] not in (0, 1, 2) or p["code"] not in (0, 1, 2, 4, 8):
            raise ValueError("unresolved competition")
        required = not p["motor"] or (arm != "no_audit" and p["audit"])
        if (required and not p["query"]) or (arm == "no_audit" and p["query"] != required):
            raise ValueError("unexpected veto or missing endogenous request")
        # Score before disclosing anything about the current target.
        right = p["motor"] == row.port
        stats.update(steps=1, correct=int(right), silent=int(not p["motor"]),
                     code_correct=int(p["code"] == row.color), requests=int(p["query"]),
                     probes=int(p["query"] and bool(p["motor"])),
                     new=int(row.new), new_correct=int(row.new and right),
                     stable=int(row.stable), stable_correct=int(row.stable and right))
        request = i in budget if arm == "random_budget" else p["query"]
        if arm in ("ungated", "no_consolidation"):
            feedback = replay[i]
        else:
            feedback = observation(name, row, request, seen)
        tape.append(feedback)
        ack = agent.feedback(*feedback)
        stats.update(reports=int(bool(feedback[0])), motor_reports=int(bool(feedback[1])),
                     spikes=ack["spikes"])
        stats["peak"] = max(stats["peak"], ack["spikes"])
    return dict(stats, state=ack["state"], tick=ack["tick"])


def stream(agent, seed, arm, cycles=0, matched=None):
    rng = Random(800_000 + seed)
    tape, records, seen = [], [], set()
    for i, (key, name, epoch, rows) in enumerate(schedule(seed, cycles)):
        if not epoch:
            seen.clear()
        tape.append([])
        record = block(agent, name, rows, arm, matched[i] if matched is not None else None,
                       rng, seen, tape[-1])
        records.append(dict(record, phase=key, epoch=epoch + 1))
    return records, tape


def aggregate(rows):
    data = {field: sum(row[field] for row in rows) for field in (
        "steps", "correct", "silent", "code_correct", "requests", "probes", "reports",
        "motor_reports", "spikes", "new", "new_correct", "stable", "stable_correct")}
    data["peak"] = max(row["peak"] for row in rows)
    return data


def summarize(rows):
    by_phase = {}
    for key in dict.fromkeys(r["phase"] for r in rows):
        panel = [r for r in rows if r["phase"] == key]
        last = max(r["epoch"] for r in panel)
        tail = [r for r in panel if r["epoch"] > last - 8]
        by_phase[key] = dict(total=aggregate(panel), tail=aggregate(tail))
    return by_phase


def restart(binary, seed, out, baseline, final, cycles):
    # Interrupt inside an epoch and during a switch. Check every prediction,
    # query, observation acknowledgement and the complete final checkpoint.
    cuts = {113, 1419}
    checkpoint = None
    with Session(binary, seed) as reference, ExitStack() as processes:
        seen = set()
        agent = None
        for key, name, epoch, rows in schedule(seed, cycles):
            if not epoch:
                seen.clear()
            for row in rows:
                if agent is None or agent.tick in cuts:
                    processes.close()
                    tick = reference.tick
                    end = min((c for c in cuts if c > tick), default=None)
                    target = out / (f"cut-{seed}-{end}.json" if end else f"resumed-{seed}.json")
                    agent = processes.enter_context(Session(binary, seed, resume=checkpoint,
                                                            save=target))
                    checkpoint = target
                p = reference.predict(row.symbols)
                other = agent.predict(row.symbols)
                feedback = observation(name, row, p["query"], seen)
                if p != other or reference.feedback(*feedback) != agent.feedback(*feedback):
                    raise ValueError(f"restart diverged at {p['tick']} in {key}")
    if reference.tick != baseline[-1]["tick"] or digest(checkpoint) != digest(final):
        raise ValueError("restart did not reproduce the original state")
    return dict(cuts=sorted(cuts), steps=reference.tick, sha256=digest(final))


class SilentWorld:
    """Expose the actual query but withhold all information during transfer."""
    def __init__(self, agent):
        self.agent = agent

    def predict(self, symbols):
        return self.agent.predict(symbols)

    def feedback(self, *_):
        return self.agent.feedback(0, 0)


def transfer(binary, seed, final, out):
    beacons, colors, _ = world.layout(seed)
    with Session(binary, seed, resume=final, save=out / f"after-walk-{seed}.json") as agent:
        walk = [world.episode(SilentWorld(agent), beacons, colors, start, False)
                for start in range(16)]
        # Negative control: two unseen tasks differ only before the two
        # observable positions. Neither emits feedback during this probe.
        hits = 0
        for room, suffix in enumerate(beacons):
            for flag in (0, 1):
                p = agent.predict([flag] + suffix)
                hits += p["motor"] == (world.forward_port(colors[room], False) ^ (3*flag))
                agent.feedback(0, 0)
    return dict(laps=sum(r["first_lap"] is not None for r in walk), episodes=len(walk),
                forward=sum(r["forward"] for r in walk), steps=len(walk)*world.STEPS,
                hidden_hits=hits, hidden_steps=2*len(beacons))


def sparse(binary, seed, mode, period):
    """Interleave a changed rare context and an unchanged frequent one."""
    beacons, colors, _ = world.layout(seed)
    cues = [beacons[colors.index(c)] for c in (0, 1)]
    with Session(binary, seed, mode) as agent:
        def present(color, changed):
            p = agent.predict(cues[color])
            port = world.forward_port(color, changed)
            if p["query"]:
                agent.feedback(1 << color, port)
            else:
                agent.feedback(0, 0)
            return dict(correct=p["motor"] == port, query=p["query"], slow=p["audit"])

        for i in range(128):
            row = present(i % 2, False)
            if i >= 112 and not row["correct"]:
                raise ValueError("sparse control failed to acquire both contexts")
        visits = []
        for _ in range(48):
            for _ in range(period - 1):
                present(0, True)
            visits.append(present(1, True))
    return dict(seed=seed, mode=mode, period=period, visits=visits)


def run_seed(binary, out, seed, cycles):
    final = out / f"memory-{seed}.json"
    with Session(binary, seed, save=final) as agent:
        rows, tape = stream(agent, seed, "full", cycles)
    panels = {"full": rows}
    for arm in ARMS[1:]:
        mode = "full" if arm == "random_budget" else arm
        with Session(binary, seed, mode) as agent:
            panel, other = stream(agent, seed, arm, matched=tape)
        if arm in ("ungated", "no_consolidation") and other != tape[:len(other)]:
            raise ValueError("paired observation mismatch")
        if arm == "random_budget" and any(r["reports"] != s["reports"]
                                          for r,s in zip(panel, rows[:len(panel)], strict=True)):
            raise ValueError("budget mismatch")
        panels[arm] = panel
    save(out / f"records-{seed}.json", panels)
    save(out / f"feedback-{seed}.json", tape)
    return (panels, restart(binary, seed, out, rows, final, cycles), transfer(binary, seed, final, out))


def run(binary, out, jobs, cycles):
    with ThreadPoolExecutor(jobs) as workers:
        loop = workers.submit(world.run, binary, out)
        futures = [workers.submit(run_seed, binary, out, s, cycles) for s in SEEDS]
        gaps = [workers.submit(sparse, binary, seed, mode, period)
                for seed in SEEDS for mode in ("full", "leaky")
                for period in (16, 1024)] if cycles else []
        runs = [f.result() for f in futures]
        summary = {k:summarize([r for p, _, _ in runs for r in p[k]]) for k in ARMS}
        result = dict(protocol="E40-1", base=BASE, seeds=SEEDS, cycles=cycles, phases=summary,
                      final=[p["full"][-1] for p, _, _ in runs], restarts=[r for _, r, _ in runs],
                      transfers=[t for _, _, t in runs], world=loop.result(),
                      effects=effects.run(binary, out), sparse=[f.result() for f in gaps])
    sources = [*sorted(SOURCE.glob("*.rs")), Path(__file__), HERE / "world.py",
               HERE / "stream.py", HERE / "effects.py", HERE.parent / "run_active_scaling.py"]
    save(out / "sources.json", {str(p.relative_to(ROOT)):digest(p) for p in sources})
    save(out / "summary.json", result)
    save(out / "manifest.json", {p.name:digest(p) for p in sorted(out.iterdir()) if p.is_file()})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--short", action="store_true", help="omit 32 long phases and the sparse controls")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    args.out.mkdir(parents=True, exist_ok=False)
    with tempfile.TemporaryDirectory() as work:
        binary = build(Path(work))
        run(binary, args.out, args.jobs, 0 if args.short else CYCLES)
    print(args.out / "summary.json")


if __name__ == "__main__":
    main()
