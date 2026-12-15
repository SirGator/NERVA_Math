"""Run LR-0077 ledger checks and replay probe masks through Research.AESM.

The sibling data are only needed for this optional empirical cross-check.
The first-loss decomposition is exploratory and uses clean probes only.
"""

import argparse
import csv
import gzip
import json
import subprocess
from collections import Counter, defaultdict
from decimal import Decimal
from itertools import groupby
from pathlib import Path

STAGES = ("pre", "early", "rest", "post", "quiet", "interference")
ROOT = Path(__file__).resolve().parents[2]


def read(folder, table):
    with gzip.open(folder / (table + ".csv.gz"), "rt", newline="", encoding="utf-8") as file:
        yield from csv.DictReader(file)


def require(ok, label):
    if not ok:
        raise ValueError(label)


def indexed(records):
    rows = {}
    for row in records:
        require(row["id"] not in rows, f"duplicate id {row['id']}")
        rows[row["id"]] = row
    return rows


def first_loss(run, observed, masks, losses):
    """Classify each lost A identity only at the first failed clean test."""
    active = int(observed["new_a"], 16)
    counts = Counter(new=active.bit_count())
    for stage in ("post", "quiet", "interference"):
        a = masks[stage, "clean", 0]
        b = masks[stage, "clean", 1]
        counts["both"] += (active & a & b).bit_count()
        counts["silent"] += (active & ~(a | b)).bit_count()
        counts["reverse"] += (active & ~a & b).bit_count()
        retained = active & a & ~b
        counts[stage] += active.bit_count() - retained.bit_count()
        active = retained
    counts["held"] = active.bit_count()
    require(active == int(observed["held_a"], 16), run["id"] + " held identities")
    require(counts["held"] == int(run["held_a"]), run["id"] + " held count")
    lost = counts["new"] - counts["held"]
    require(lost == counts["both"] + counts["silent"] + counts["reverse"], run["id"] + " loss")
    if run["cohort"] in ("confirm", "repeat") and run["n"] == "256" and run["mixed"] == "True":
        if run["budget"] == "mid" and run["arm"] in ("fixed", "lag", "edge", "both", "protect", "lock"):
            losses[run["cohort"], run["arm"]].update(counts)


def replay(run, observed, windows, losses):
    key = run["id"]
    n = int(run["n"])
    finite = run["budget"] != "free"
    masks = {}
    totals = Counter()
    end = initial = None
    for row in windows:
        if row["test"] != "train":
            item = row["stage"], row["test"], int(row["index"])
            require(item not in masks, f"{key} duplicate {item}")
            masks[item] = int(row["cells"], 16)
            continue
        require(int(row["at"]) == 32000 * totals["windows"], key + " clock")
        totals["windows"] += 1
        for field in (
            "demand", "spent", "discarded", "supplied", "shortage",
            "born", "removed", "formed", "pruned",
        ):
            amount = int(row[field])
            require(amount >= 0, f"{key} negative {field}")
            totals[field] += amount
        if finite:
            before = int(row["before"])
            if initial is None:
                initial = before
            else:
                require(before == end, key + " store discontinuity")
            end = int(row["after"])
            require(
                before + int(row["supplied"]) == end + int(row["spent"]) + int(row["discarded"]),
                key + " window ledger",
            )
        require(int(row["demand"]) == int(row["spent"]) + int(row["shortage"]), key + " cost")
        floor = (
            16 * int(row["born"]) + 8 * int(row["formed"])
            + 2 * int(row["delay_changes"]) + 4 * int(row["moved"])
        )
        require(floor <= int(row["spent"]), key + " unpaid structural change")
    require(totals.pop("windows", 0) == 50, key + " horizon")
    for field, amount in totals.items():
        require(amount == int(run[field]), f"{key} inconsistent {field}")
    if finite:
        require(
            initial + totals["supplied"] == end + totals["spent"] + totals["discarded"],
            key + " population ledger",
        )
    require(n + totals["born"] == int(run["end_n"]) + totals["removed"], key + " cells")
    require(totals["born"] <= n, key + " founder slots")
    require(
        int(run["initial_s"]) + totals["formed"] == int(run["end_s"]) + totals["pruned"],
        key + " turnover",
    )

    first_loss(run, observed, masks, losses)
    base = [masks[stage, "clean", i] for stage in STAGES for i in range(2)]
    variants = [("omit", "robust")]
    if run["cohort"] == "debian":
        variants.append(("zoom", "zoom"))
    for test, field in variants:
        probes = base + [masks["interference", test, i] for i in range(2)]
        answers = []
        for phase in ("new", field):
            for direction in ("a", "b"):
                name = phase + "_" + direction
                answer = int(observed[name], 16)
                require(answer.bit_count() == int(run[name]), f"{key} count {name}")
                answers.append(answer)
        pairs = min(int(run[field + "_a"]), int(run[field + "_b"]))
        require(int(run[field + "_joint"]) == int(pairs > 0), key + " joint")
        if test == "omit":
            require(pairs == int(run["paired_cells"]), key + " pair count")
        yield " ".join(map(str, (n, pairs, *probes, *answers)))


def check_children(folder):
    """Compare measured pre-spike gaps and amplitudes to the two Lean bounds.

    The first impulse is applied at rest. Single impulses require no gap.
    The 0.8 bound is explicitly retrospective and uses a longer separation.
    """
    expected = indexed_by_session(folder)
    seen = set()
    minima = {}
    maxima = {}
    for row in read(folder, "children"):
        session = row["session"]
        key = (session, row["child"])
        require(key not in seen, f"duplicate child {key}")
        seen.add(key)
        expected[session] -= 1
        variant = tuple(session.rsplit("-", 2)[1:])
        if variant[0] == "1.4":
            continue
        required_gap = {"0.4": 6000, "0.8": 8000}[variant[0]]
        arrivals = int(row["arrivals_until_first"])
        if arrivals:
            peak = Decimal(row["peak_amplitude"])
            require(peak <= Decimal(variant[0]), f"amplitude outside model {key}")
            maxima[variant] = max(maxima.get(variant, peak), peak)
        if arrivals > 1:
            gap = int(row["min_gap_us"])
            require(gap >= required_gap, f"separation outside model {key}")
            minima[variant] = min(minima.get(variant, gap), gap)
        require(int(row["spikes"]) == 0, f"unexpected child spike {key}")
    require(seen and not any(expected.values()), "child coverage")
    for group in sorted(minima):
        print(f"starter/limit {group}, minimum gap {minima[group]} us, peak {maxima[group]}")


def indexed_by_session(folder):
    runs = {}
    for row in read(folder, "birth_runs"):
        require(row["session"] not in runs, "repeated birth session")
        runs[row["session"]] = int(row["born"])
    return runs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("results", type=Path)
    parser.add_argument("--children", type=Path, help="aesm_paths/results for the separate birth study")
    args = parser.parse_args()
    folder = args.results
    if args.children:
        check_children(args.children)
    runs = indexed(read(folder, "runs"))
    identities = indexed(read(folder, "identities"))
    with gzip.open(folder / "manifest.json.gz", "rt", encoding="utf-8") as file:
        groups = json.load(file)["groups"]
    scheduled = [spec["id"] for group in groups.values() for spec in group]
    require(set(scheduled) == set(runs) == set(identities), "session coverage")
    require(len(scheduled) == len(runs), "repeated session in manifest")
    rows = []
    losses = defaultdict(Counter)
    sessions = 0
    for key, windows in groupby(read(folder, "windows"), key=lambda row: row["id"]):
        rows.extend(replay(runs.pop(key), identities.pop(key), windows, losses))
        sessions += 1
    require(not runs and not identities and sessions > 0, "missing or empty AESM series")
    subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "--run", "research/validation/ReplayAESM.lean"],
        cwd=ROOT, input="\n".join(rows) + "\n", text=True, check=True,
    )
    fields = ("new", "held", "post", "quiet", "interference", "both", "silent", "reverse")
    print("cohort arm", *fields)
    for (cohort, arm), counts in sorted(losses.items()):
        print(cohort, arm, *(counts[k] for k in fields))
    print(f"{sessions} sessions, {50 * sessions} training windows, {len(rows)-sessions} extra zoom probes")


if __name__ == "__main__":
    main()
