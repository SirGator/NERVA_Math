"""Check structural growth in the sealed Sensory start or the delayed-image experiment."""

import gzip
import json
from argparse import ArgumentParser
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
from struct import pack, unpack

JOURNAL = "071099310524295161f309018c2a5028ca5dd173e037f54119af0be99bba1d06"
PROJECTION = "2c74f48e873b3169ac966714e3068b1d88fcf4ee7b8f8dcb4ebbe5fc4222952a"
HALF = Fraction(1, 2)
INITIAL = 5 * HALF
CORE = range(256, 512)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def read(path):
    with gzip.open(path) as stream:
        return json.load(stream)


def drive(number):
    """The observer exports the complete binary32 value into JSON."""
    require(0 <= number <= 3 and unpack("f", pack("f", number))[0] == number, "drive")
    return Fraction(number)


def check(folder):
    meta = json.loads((folder / "meta.json").read_bytes())
    header = read(folder / "header.json.gz")
    journal = (folder / "journal.jsonl").read_bytes()
    require(sha256(journal).hexdigest() == meta["journal_sha256"] == JOURNAL, "journal")
    rows = [json.loads(line) for line in journal.splitlines()]
    require(len(rows) == meta["observations"] == 200 and meta["completed"], "horizon")
    require(header["window_us"] == 50000 and not header.get("offset"), "clock")
    cells = header["cells"]
    require([c[0] for c in cells if 1 <= c[1] <= 8] == list(CORE), "core samples")
    indices = [j for j, c in enumerate(cells) if 1 <= c[1] <= 8]
    layout = header["hemispheres"]
    require(layout["recipe"] == {"sizes": [64] * 4, "bridges": 1, "tissue": {"Clusters": 4}},
            "initial ring")
    require([len(p) for p in layout["parts"]] == [64] * 4, "hemisphere sizes")
    part = {cell: i for i, group in enumerate(layout["parts"]) for cell in group}
    require(part.keys() == set(CORE), "partition")
    stock = header["initial"]["synapses"]
    require(stock == 2783, "initial stock")
    previous = dict.fromkeys(CORE, INITIAL)
    net = dict.fromkeys(CORE, Fraction(0))
    births = dict.fromkeys(CORE, 0)
    pairs = set()
    projection = sha256()
    cohort = [layout, stock, [cells[j][:2] for j in indices]]
    projection.update(json.dumps(cohort, separators=(",", ":"), sort_keys=True).encode() + b"\n")
    matrix = [[0] * 4 for _ in range(4)]
    first_four = []
    late_peak = 0
    last_nonzero = -1
    for i, row in enumerate(rows):
        require((row["i"], row["start"], row["end"]) ==
                (i, i * 50000 + 1, (i + 1) * 50000), "window order")
        w = read(folder / "windows" / f"{i}.json.gz")
        added = w["growth"]
        require(row["removed"] == 0 and not w["pruned"], "unexpected pruning")
        require(len(added) == row["formed"] and len(w["state"]) == len(cells), "counts")
        raw = [w["state"][j][3] for j in indices]
        payload = json.dumps([added, w["pruned"], raw], separators=(",", ":"), allow_nan=False)
        projection.update(payload.encode() + b"\n")
        residual = dict(zip(CORE, map(drive, raw), strict=True))
        if max(residual.values()) > 0:
            last_nonzero = row["end"]
        targets = set()
        for edge, src, dst in added:
            require(edge == stock and src in CORE and dst in CORE and src != dst, "contact")
            require((src, dst) not in pairs and dst not in targets, "duplicate")
            pairs.add((src, dst))
            targets.add(dst)
            matrix[part[src]][part[dst]] += 1
            stock += 1
        require(stock == row["synapses"], "balance")
        if w["structure"] is not None:
            require(stock == w["structure"]["synapses"], "snapshot")
        if row["end"] % 100000:
            require(not targets, "off-clock formation")
            continue
        period = i // 2
        for cell, post in residual.items():
            born = int(cell in targets)
            # Undo only the recorded debit. The pre-commit drive is inferred,
            # while the residual is measured independently at every window end.
            before = drive(post + born * HALF)
            change = before - previous[cell]
            net[cell] += change
            require(post + (births[cell] + born) * HALF == INITIAL + net[cell], "debit")
            if period < 4:
                require(born and (period + 1) * HALF < INITIAL + net[cell], "early gate")
            else:
                require(net[cell] <= 0 and before <= HALF and not born, "late gate")
            births[cell] += born
        previous = residual
        if period < 4:
            first_four.append([float(min(residual.values())), float(max(residual.values()))])
        else:
            late_peak = max(late_peak, max(residual.values()))
    require(projection.hexdigest() == PROJECTION, "different structural projection")
    return {
        "deadlines": len(rows) // 2,
        "checked_targets": len(CORE) * (len(rows) // 2),
        "initial": header["initial"]["synapses"],
        "final": stock,
        "births_per_cell": sorted(set(births.values())),
        "new_sources": len({a for a, _ in pairs}),
        "growth_by_source_target": matrix,
        "first_four_residual_ranges": first_four,
        "later_deadline_maximum": float(late_peak),
        "all_zero_from_us": last_nonzero + 50000 if last_nonzero < rows[-1]["end"] else None,
    }


def check_onset(path):
    """Check the 24 aggregate records, not the unarchived individual trajectories."""
    report = json.loads(path.read_bytes())
    starts = report["starts"]
    require(report["windows"] == 40 and set(starts) == {str(s) for s in range(33033, 33041)},
            "onset panel")
    totals = [0, 0, 0]
    strict_middle = []
    minima = []
    for seed, arms in starts.items():
        require(set(arms) == {"0", "20", "40"}, "unpaired starts")
        counts = []
        for j, delay in enumerate((0, 20, 40)):
            arm = arms[str(delay)]
            require(arm["delay_windows"] == delay and arm["during_dark"] == arm["lost"] == 0,
                    "unexpected delay, early growth or pruning")
            hist = arm["per_cell"]
            require(set(hist) <= {"4", "5"} and sum(hist.values()) == 256, "target histogram")
            fifth = hist.get("5", 0)
            require(arm["fifth"] == fifth and arm["new"] == 1024 + fifth, "fifth count")
            require(arm["first_six_deadlines"] == [256] * 4 + [fifth, 0], "formation times")
            residual = arm["lowest_fifth_residual"]
            if fifth:
                require(residual is not None and drive(residual) > 0, "nonpositive fifth residual")
                minima.append(drive(residual))
            else:
                require(residual is None, "minimum without a fifth formation")
            counts.append(fifth)
            totals[j] += fifth
        first, middle, last = counts
        require(first < last and first <= middle <= last, "paired ordering")
        if first < middle < last:
            strict_middle.append(int(seed))
    canonical = json.dumps(report, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()
    require(sha256(canonical).hexdigest() == "150c277b3b89bad3d35bb9b817317f63e218b1cc509c76652652735439fd6435",
            "different onset archive")
    return {
        "targets_per_delay": 256 * len(starts),
        "fifth_by_delay": totals,
        "strict_middle": sorted(strict_middle),
        "minimum_fifth_residual": float(min(minima)),
    }


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("--onset", action="store_true", help="read onset.json instead of a run")
    args = parser.parse_args()
    print(json.dumps((check_onset if args.onset else check)(args.source), indent=2))
