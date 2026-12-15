"""LR-0079. Replay all response masks in Lean and inspect paired set changes."""

import argparse
import csv
import gzip
import subprocess
from collections import Counter, defaultdict
from decimal import Decimal
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
AB = ("pre", "early", "rest", "post", "quiet", "interference", "omit")
EXTRA = ("before_c", "after_c", "after_ab")
SETS = ("new_a", "new_b", "held_a", "robust_a", "held_b", "robust_b", "shared_post", "lost_silent")
C_SETS = ("new_c", "after_a", "after_b", "distinct_c")
SIZES = {"reference": 100, "one": 1696, "two": 1696, "delay1": 384, "delay2": 384,
         "aba1": 64, "aba2": 64, "lag1": 256, "lag2": 256}


def group_path(base, name):
    if name.startswith("delay"):
        return base / "timing" / name
    if name.startswith(("lag", "aba")):
        return base / "checks" / name
    return base / name


def require(ok, label):
    if not ok:
        raise ValueError(f"LR-0079 inconsistency at {label}")


def table(folder, name):
    with gzip.open(folder / f"{name}.csv.gz", "rt", encoding="utf-8", newline="") as stream:
        yield from csv.DictReader(stream)


def check_windows(folder, runs):
    states, paid, demand = {}, Counter(), Counter()
    for row in table(folder, "windows"):
        key = row["id"]
        run = runs[key]
        step, stock, edges, spent = states.get(key, (0, None, 8 * int(run["n"]), 0))
        v = {k: int(row[k]) for k in ("window", "s", "before", "after", "spent", "discarded",
                                     "supplied", "demand", "shortage", "born", "removed", "moved",
                                     "formed", "pruned")}
        require(min(v.values()) >= 0 and not (v["moved"] or v["born"] or v["removed"]), key)
        require(step == v["window"] and (step == 0 or stock == v["before"]), key)
        require(v["demand"] == v["spent"] + v["shortage"], key)
        if not run["arm"].endswith(("free", "pool")):
            require(v["before"] + v["supplied"] == v["after"] + v["spent"] + v["discarded"], key)
        if step < 50:
            paid[key] += v["spent"]
            demand[key] += v["demand"]
        edges += v["formed"] - v["pruned"]
        require(edges == v["s"], key)
        states[key] = (step + 1, v["after"], edges, spent + v["spent"])
    require(states.keys() == runs.keys(), "missing trace")
    for key, (steps, _, edges, spent) in states.items():
        run = runs[key]
        if "spent_50" in run:
            require((paid[key], demand[key]) == (int(run["spent_50"]), int(run["demand_50"])), key)
        require((steps, edges, spent) == tuple(int(run[f]) for f in ("windows", "s_end", "spent")), key)


def paired(group, hits, runs):
    """Diagnose the subset assumption needed for the thinning theorem."""
    stats = Counter()
    for key, run in runs.items():
        if run["arm"] != "fixed" or int(run["n"]) != 256 or int(run["common"]) != 0:
            continue
        other = key.removesuffix("fixed") + "lateral"
        a, b = hits[key]["interference"]
        x, y = hits[other]["interference"]
        thins = not (x & ~a or y & ~b)
        valid = bool(a and b and x and y)
        i, j, u, v = (a & b).bit_count(), (x & y).bit_count(), (a | b).bit_count(), (x | y).bit_count()
        gain = valid and i * v > j * u
        if valid and thins:
            require(gain == ((i - j)*u > i*(u - v)), ("thinning", key))
        stats.update(paired=1, bilateral=int(valid), subsets=int(thins), gain=int(gain),
                     gain_subset=int(gain and thins), expansion=int(bool(x & ~a or y & ~b)))
    require(stats["paired"] == 32, group)
    print(group, "paired after interference", dict(stats), flush=True)


def check_group(folder):
    group = folder.name
    require(group in SIZES, group)
    payload = []
    runs = {}
    for run in table(folder, "runs"):
        key = run["id"]
        require(key not in runs and run["group"] == group, key)
        require(key == "-".join(run[k] for k in ("group", "seed", "family", "n", "common", "arm")), key)
        runs[key] = run
    require(len(runs) == SIZES[group], "incomplete trial set")
    check_windows(folder, runs)
    hits, ports = defaultdict(dict), {}
    for r in table(folder, "probes"):
        key, stage = r["id"], r["stage"]
        run = runs[key]
        n, m = int(r["n"]), int(r["ports"])
        bits, a, b = (int(r[k], 16) for k in ("ports_mask", "a", "b"))
        require(ports.setdefault((run["family"], n), bits) == bits and n == int(run["n"])
                and m == 64 and stage not in hits[key], (key, stage))
        shared, union, diff, active = (int(r[k]) for k in ("intersection", "union", "exclusive", "valid"))
        if union:
            require(abs(Fraction(r["jaccard"]) - Fraction(shared, union)) <= Fraction(1, 10**12), key)
        else:
            require(not r["jaccard"], key)
        require(int(r["silent"]) == int(not a) + int(not b), key)
        require(int(r["saturated"]) == sum(10*x.bit_count() >= 9*(n-m) for x in (a, b)), key)
        require((a.bit_count(), b.bit_count()) == (int(r["active_a"]), int(r["active_b"])), key)
        if int(run["common"]) == 32:
            require(a == b, (key, "identical drives"))
        hits[key][stage] = (a, b)
        ratio = Decimal(r["separation"]).as_integer_ratio()
        payload.append((n, m, bits, a, b, shared, union, diff, active, *ratio))
    require(hits.keys() == runs.keys(), "missing probe pair")
    probes = len(payload)
    seen = set()
    for row in table(folder, "identities"):
        key = row["id"]
        run = runs[key]
        extended = int(run["windows"]) == 70
        stages = AB + EXTRA if extended else AB
        keys = SETS + C_SETS if extended else SETS
        require(key not in seen and hits[key].keys() == set(stages), (key, "protocol"))
        seen.add(key)
        masks = {k: int(row[k], 16) for k in keys}
        require(all(masks[k].bit_count() == int(run[k]) for k in keys), key)
        for level in ("new", "held", "robust"):
            joint = bool(masks[level + "_a"] and masks[level + "_b"])
            require(int(run[level + "_joint"]) == joint, key)
        if extended:
            for c in ("new_c", "distinct_c"):
                require(int(run["joint_" + c]) == bool(masks[c] and masks["after_a"]
                                                       and masks["after_b"]), key)
        payload.append((int(run["n"]), *(m for s in stages for m in hits[key][s]), *masks.values()))
    require(seen == runs.keys(), "missing identity rows")
    if group in ("one", "two"):
        paired(group, hits, runs)
    print(group, len(runs), "sessions and", probes, "pairs", flush=True)
    return payload


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path, nargs="?",
                        default=ROOT.parent / "NERVA_Modell/research/separation/results")
    parser.add_argument("--groups", nargs="+", choices=SIZES, default=list(SIZES))
    args = parser.parse_args()
    lines = [" ".join(map(str, row)) for g in args.groups for row in check_group(group_path(args.folder, g))]
    subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--run",
                    "research/validation/ReplayRegulation.lean"], cwd=ROOT,
                   input="\n".join(lines) + "\n", text=True, check=True)


if __name__ == "__main__":
    main()
