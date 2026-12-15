"""LR-0078. Check the two archived tables against probes and run the Lean replay.

Python transports the 22 pairs of responses, checks counts and computes
exploratory identity intersections. No state or evaluation leaves this process
except for Lean's read-only verification of the eleven cell sets.
"""

import argparse
import csv
import gzip
import subprocess
from collections import Counter, defaultdict
from decimal import Decimal
from itertools import product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
ARMS = ("fixed", "add", "prune", "both", "swap", "random", "repeat", "repeat_fixed", "frozen")
GRIDS = {
    "one": (range(78001, 78009), range(781, 785)),
    "two": (range(78011, 78019), range(791, 795)),
    "debian": (range(78021, 78027), range(81, 87)),
}
ENTRY_ARMS = ("fixed", "repeat_fixed", "add_full", "add_four", "add_share",
              "swap_full", "swap_four", "swap_share", "repeat_share")
ENTRY_GRIDS = {
    "three": (range(78031, 78039), range(801, 805)),
    "four": (range(78041, 78049), range(811, 815)),
}
STAGES = ("pre", "early", "rest", *(f"b{i:02}" for i in range(1, 17)),
          "quiet", "interference", "omit")
CUTS = ("cut_all", "cut_new", "cut_old")
VIEWS = ("zoom", "move", "novel", "novel_zoom", "novel_move")
OUTCOMES = ("new_a", "new_b", "held_a", "held_b", "robust_a", "robust_b", "first_both",
            "first_silent", "first_reverse", "recovered", "uninterrupted")


def rows(folder, name):
    with gzip.open(folder / f"{name}.csv.gz", "rt", encoding="utf-8", newline="") as stream:
        yield from csv.DictReader(stream)


def require(ok, label):
    if not ok:
        raise ValueError(f"LR-0078 mismatch in {label}")


def verify(counts, probes, masks, transfer):
    """Check all counts on cuts and transfer probes using binary masks."""
    sid = counts["id"]

    def match(key, value):
        require(int(counts[key]) == value, (sid, key))

    def only(stage, direction):
        return probes[stage, direction] & ~probes[stage, "b" if direction == "a" else "a"]

    for key, mask in masks.items():
        match(key, mask.bit_count())
    for name in ("new", "held", "robust"):
        match(name + "_joint", int(bool(masks[name + "_a"] and masks[name + "_b"])))
    before = masks["new_a"] & only("b16", "a")
    both = probes["b16", "a"] & probes["b16", "b"]
    active = probes["b16", "a"] | probes["b16", "b"]
    for cut in CUTS:
        after = masks["new_a"] & only(cut, "a")
        match(cut + "_restored", (after & ~before).bit_count())
        match(cut + "_both_to_a", (after & both).bit_count())
        match(cut + "_silenced", (masks["new_a"] & active &
                                  ~(probes[cut, "a"] | probes[cut, "b"])).bit_count())
        match(cut + "_lost_a", (before & ~after).bit_count())

    stats = Counter(robust=masks["robust_a"].bit_count(),
                    recovered=(masks["robust_a"] & masks["recovered"]).bit_count(),
                    joint=int(counts["robust_joint"]),
                    continuous=int(bool(masks["robust_a"] & masks["uninterrupted"]
                                        and masks["robust_b"])))
    if counts["cohort"] == "debian":
        for tag, base, move in (("equal_move", "interference", "move"),
                                ("equal_novel_move", "novel", "novel_move")):
            require(transfer[tag] == "1", (sid, tag, "changed positive projection"))
            require(all(probes[base, k] == probes[move, k] for k in "ab"),
                    (sid, tag, "changed response"))
        retained = {k: masks["held_" + k] for k in "ab"}
        for stage in VIEWS:
            a = masks["held_a"] & only(stage, "a")
            b = masks["held_b"] & only(stage, "b")
            match(stage + "_a", a.bit_count())
            match(stage + "_b", b.bit_count())
            match(stage + "_joint", int(bool(a and b)))
            robust_a, robust_b = a & masks["robust_a"], b & masks["robust_b"]
            for key, value in (("a", robust_a.bit_count()), ("b", robust_b.bit_count()),
                               ("joint", int(bool(robust_a and robust_b)))):
                require(int(transfer[stage + "_" + key]) == value, (sid, stage, key))
            retained["a"] &= a
            retained["b"] &= b
            stats[stage] = int(bool(a and b))
            if stage == "move":
                stats["same_pair"] = int(bool(retained["a"] and retained["b"]))
        stats["all_views"] = int(bool(retained["a"] and retained["b"]))
    return stats


def replay(folder, grids, arms):
    expected = {f"{group}-{s}-{f}-{a}" for group, grid in grids.items()
                for s, f, a in product(*grid, arms)}
    counts, transfer = {}, {}
    if "debian" in grids:
        with (folder / "transfer.csv").open(newline="", encoding="utf-8") as file:
            for audit in csv.DictReader(file):
                require(audit["id"] not in transfer, audit["id"])
                transfer[audit["id"]] = audit
        require(transfer.keys() == {i for i in expected if i.startswith("debian-")}, "transfer grid")
    for run in rows(folder, "runs"):
        sid = run["id"]
        require(sid in expected and sid not in counts, sid)
        counts[sid] = run
    require(counts.keys() == expected, "experiment grid")
    probes = defaultdict(dict)
    for row in rows(folder, "windows"):
        if row["direction"] == "train":
            continue
        sid = row["id"]
        key = (row["stage"], row["direction"])
        mask = int(row["cells"], 16)
        require(sid in expected and key not in probes[sid] and 0 <= mask < 2**256, (sid, key))
        probes[sid][key] = mask
    payload, totals, prefixes = [], defaultdict(Counter), {}
    for trajectory in rows(folder, "trajectories"):
        sid = trajectory["id"]
        require(sid in expected, sid)
        expected.remove(sid)
        run = counts[sid]
        fields = ("cohort", "seed", "family", "arm")
        require(sid == "-".join(trajectory[k] for k in fields) and
                all(trajectory[k] == run[k] for k in fields) and
                trajectory["n"] == run["n"] == "256", sid)
        arm, group = run["arm"], run["cohort"]
        stages = STAGES + CUTS + (VIEWS if group == "debian" else ())
        require(set(product(stages, "ab")) == probes[sid].keys(), (sid, "branches"))
        source = [int(trajectory[f"{s}_{k}"], 16) for s, k in product(STAGES, "ab")]
        require(source == [probes[sid][s, k] for s, k in product(STAGES, "ab")], sid)
        mask = {k: int(trajectory[k], 16) for k in OUTCOMES}
        if arm != "frozen":
            key = (group, run["seed"], run["family"])
            signature = (run["prefix_sha"], mask["new_a"])
            require(prefixes.setdefault(key, signature) == signature, (sid, "A prefix"))
        totals[group, arm].update(verify(run, probes[sid], mask, transfer.get(sid)))
        payload.append(" ".join(map(str, (256, *source, *mask.values()))))
    require(not expected, "incomplete trajectories")
    subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--run",
                    "research/validation/ReplaySelectivity.lean"], cwd=ROOT,
                   input="\n".join(payload) + "\n", text=True, check=True)
    for group in grids:
        for arm in arms:
            print(group, arm, dict(totals[group, arm]))


def check_children(folder):
    """Check empirical triplet flags where a first-spike record exists.

    Silent cells lack an arrival trace in this table. The trajectory-level
    'sufficient' flag for these cells is a reported upstream measurement.
    """
    seen, groups = set(), defaultdict(Counter)
    for row in rows(folder, "children"):
        key = (row["name"], row["child"])
        require(key not in seen, key)
        seen.add(key)
        group, _, _, arm = row["name"].split("-")
        count = groups[group, arm]
        fired, flag = int(row["fired"]), int(row["sufficient"])
        require(fired in (0, 1) and flag in (0, 1), key)
        require(bool(fired) == bool(row["first_us"]), key)
        three = int(row["recent_sources"]) == 3
        require(bool(row["first_span_us"]) == bool(row["first_min_amplitude"]) == three, key)
        if fired:
            hit = three and int(row["first_span_us"]) <= 400 and (
                Decimal(row["first_min_amplitude"]) >= Decimal("0.36"))
            require(hit == bool(flag), (key, "observed triplet"))
        count.update(born=1, fired=fired, three_recent=int(three), sufficient=flag,
                     sufficient_silent=flag * (1-fired))
    require(groups, "missing children")
    with (folder / "summary.csv").open(newline="", encoding="utf-8") as file:
        for record in csv.DictReader(file):
            key = (record["series"], record["arm"])
            require(key in groups, key)
            values = groups.pop(key)
            require(all(values[k] == int(record[k]) for k in values), key)
            if key[1] == "active":
                print(key[0], key[1], dict(values))
    require(not groups, "missing group totals")
    print(f"Checked {len(seen)} child records")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path, nargs="?",
                        default=ROOT.parent / "NERVA_Modell/research/selectivity/results")
    parser.add_argument("--children", type=Path)
    parser.add_argument("--entry", action="store_true", help="also check the entry/ series")
    args = parser.parse_args()
    if args.children:
        check_children(args.children)
    replay(args.folder, GRIDS, ARMS)
    if args.entry:
        replay(args.folder / "entry", ENTRY_GRIDS, ENTRY_ARMS)
