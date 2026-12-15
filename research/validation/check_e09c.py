"""Post-hoc comparison of the LR-0075 two-pulse model with E09c data.

Run without raw sessions for the end-weight radius check. The optional
--archive verifies the premises of acquired_selectivity at every update.
No data from this comparison enter the simulation or its configuration.
"""

import argparse
import csv
import gzip
import hashlib
import json
import math
from pathlib import Path


def read_rows(path):
    with gzip.open(path, "rt", encoding="utf-8", newline="") as stream:
        return list(csv.DictReader(stream))


def require(condition, where):
    if not condition:
        raise ValueError(where)


def radius(first, second):
    """Research.Temporal.Integration.integration_radius at threshold one."""
    require(0 < first < 1 and 0 < second < 1, "subthreshold pulses required")
    return -4000 * math.log((1 - second) / first)


def band(weights):
    # For sequence XY the correct target is U, for YX it is V. If the
    # input gap is smaller than 2000, the shorter path arrives first.
    xu, yu, xv, yv = weights
    left = min(radius(yu, xu), radius(xv, yv))
    right = min(radius(xu, yu), radius(yv, xv))
    # The other target receives these inputs with a gap of 2000 + g.
    # This check also covers g = 0 (the two simultaneous inputs).
    require(max(radius(xv, yv), radius(yu, xu)) < 2000, "off-target spike possible")
    return 2000 - left, 2000 + right


def digest(obj):
    raw = json.dumps(obj, separators=(",", ":"), sort_keys=True, allow_nan=False)
    return hashlib.sha256(raw.encode()).hexdigest()


def check_blocks(archive, key, first, final, record, gains, steps):
    with gzip.open(archive / (key + ".json.gz"), "rt", encoding="utf-8") as stream:
        raw = json.load(stream)
    for name in ("request", "output"):
        require(digest(raw[name]) == record[name + "_sha"], key + " " + name)
    require(raw["request"]["delays"] == [3000, 1000, 1000, 3000], key)
    require(raw["output"][-1]["weights"] == final, key)
    for block in (0, 1):
        start = 2 * (first ^ block)
        indices = [i for i, tag in enumerate(raw["tags"]) if tag[:2] == ["train", block]]
        require(len(indices) == 16 and indices[0] > 0, key)
        require(indices == list(range(indices[0], indices[0] + 16)), key)

        def weights(i):
            return raw["output"][i]["weights"][start : start + 2]

        previous = weights(indices[0] - 1)
        require(all(0.455 <= w <= 0.485 for w in previous), key + " initial")
        for i in indices:
            current = weights(i)
            gain = sum(current) - sum(previous)
            require(gain >= 0, key + " decreasing total")
            if sum(previous) < 1:
                gains.append(gain)
                require(gain >= 0.009, key + " lower bound")
            for x, y in zip(previous, current, strict=True):
                steps.append(y - x)
                require(y - x <= 0.0051, key + " upper bound")
            previous = current


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("results", type=Path)
    parser.add_argument("--archive", type=Path)
    args = parser.parse_args()
    trials = read_rows(args.results / "pairing_trials.csv.gz")
    records = {r["id"]: r for r in read_rows(args.results / "pairing_runs.csv.gz")}
    indices = set()
    lower, upper, gains, steps = [], [], [], []
    probes = errors = 0
    for row in trials:
        if row["arm"] != "paired":
            continue
        key = f"paired-{row['seed']}-{row['first']}"
        require(key not in indices, key + " duplicate")
        indices.add(key)
        final = [float(row[f"end_{j}"]) for j in range(4)]
        lo, hi = band(final)
        lower.append(lo)
        upper.append(hi)
        for k, v in row.items():
            if k.startswith("gap_"):
                probes += 1
                errors += (lo <= int(k[4:]) <= hi) != bool(int(v))
        require(row["sync"] == "0", key + " simultaneous")
        if args.archive:
            check_blocks(args.archive, key, int(row["first"]), final, records[key], gains, steps)
    require(len(indices) == 128 and probes == 1152, "unexpected E09c sample")
    print(f"{errors}/{probes} mismatches at positive gaps, {len(indices)} sessions")
    print(f"lower endpoints {min(lower):.2f} to {max(lower):.2f} us")
    print(f"upper endpoints {min(upper):.2f} to {max(upper):.2f} us")
    if args.archive:
        print(f"{len(gains)} subthreshold pairs, minimum total gain {min(gains):.9f}")
        print(f"{len(steps)} contact updates, maximum gain {max(steps):.9f}")
    require(errors == 0, "gap predictions differ from the recorded E09c pilot")


if __name__ == "__main__":
    main()
