"""E-34. Run the fixed-size paired context experiment on CPU."""

import argparse
import csv
import json
import math
import subprocess
import tempfile
from collections import defaultdict
from itertools import product
from pathlib import Path
from statistics import mean
from typing import NamedTuple

from run_active_scaling import REVISIONS, build, sources


PATTERNS = ("same_end", "last_cue")
SEEDS = (113, 157, 211)
LABELS = (0, 32, 96, 384)
SPLITS = {"seen": 8, "fresh": 64}
WORLDS = ("forward", "reverse", "null")


class Pair(NamedTuple):
    contrast: float
    forward_hits: int
    reverse_hits: int
    ties: int
    forward_nll: float
    reverse_nll: float


def read_pairs(path):
    groups = defaultdict(lambda: defaultdict(dict))
    with path.open(newline="") as stream:
        for row in csv.DictReader(stream, delimiter="\t"):
            key = row["pattern"], int(row["seed"]), int(row["labels"]), row["split"]
            data = groups[key][row["world"]]
            filler = row["filler"]
            if filler in data:
                raise ValueError(f"duplicate pair {key} {row['world']} {filler}")
            pair = Pair(
                float(row["contrast"]), int(row["forward_hits"]), int(row["reverse_hits"]),
                int(row["ties"]), float(row["forward_nll"]), float(row["reverse_nll"]),
            )
            if (
                not all(math.isfinite(value) for value in pair)
                or sum(pair[1:4]) != 2 or min(pair[1:4]) < 0 or min(pair[4:]) < 0
                or not math.isclose(pair.contrast, pair.reverse_nll - pair.forward_nll, abs_tol=1e-12)
            ):
                raise ValueError(f"invalid metrics for {key} {row['world']} {filler}")
            data[filler] = pair
    if set(groups) != set(product(PATTERNS, SEEDS, LABELS, SPLITS)):
        raise ValueError("missing or unexpected groups")
    panels = {split: set(groups[(PATTERNS[0], SEEDS[0], 0, split)]["forward"]) for split in SPLITS}
    if panels["seen"] & panels["fresh"]:
        raise ValueError("overlapping evaluation panels")
    for key, worlds in groups.items():
        split = key[-1]
        if set(worlds) != set(WORLDS) or any(
            len(data) != SPLITS[split] or set(data) != panels[split] for data in worlds.values()
        ):
            raise ValueError(f"incomplete comparison panel for {key}")
        if key[2] == 0 and not worlds["forward"] == worlds["reverse"] == worlds["null"]:
            raise ValueError(f"different starting predictions for {key}")
    return groups


def metrics(data):
    return {
        "contrast": mean(pair.contrast for pair in data.values()),
        "forward_pairs": sum(pair.forward_hits == 2 for pair in data.values()),
        "reverse_pairs": sum(pair.reverse_hits == 2 for pair in data.values()),
        "ties": sum(pair.ties for pair in data.values()),
        "forward_nll": mean(pair.forward_nll for pair in data.values()),
        "reverse_nll": mean(pair.reverse_nll for pair in data.values()),
    }


def summarize(output):
    groups = read_pairs(output / "pairs.tsv")
    stages = []
    passed = {pattern: [] for pattern in PATTERNS}
    for (pattern, seed, labels, split), worlds in groups.items():
        forward, reverse, null = (worlds[world] for world in WORLDS)
        paired = sum(
            row.forward_hits == 2 and reverse[filler].reverse_hits == 2
            for filler, row in forward.items()
        )
        f, r, n = (metrics(data) for data in (forward, reverse, null))
        f["assigned_contrast"] = f["contrast"]
        r["assigned_contrast"] = -r["contrast"]
        n["balanced_nll"] = mean((n["forward_nll"], n["reverse_nll"]))
        # Secondary diagnostic only. Compare the same unflipped contrast in
        # all worlds, paired by filler, so shared initial biases cancel.
        ordered = sum(
            row.contrast > null[filler].contrast > reverse[filler].contrast
            for filler, row in forward.items()
        )
        stages.append({
            "pattern": pattern, "seed": seed, "labels": labels, "split": split,
            "paired": paired, "total": len(forward), "forward": f, "reverse": r, "null": n,
            "ordered_around_null": ordered,
            "half_contrast_difference": (f["contrast"] - r["contrast"]) / 2,
        })
        if labels == LABELS[-1] and split == "fresh":
            beats_null = (
                f["forward_pairs"] > n["forward_pairs"]
                and r["reverse_pairs"] > n["reverse_pairs"]
            )
            if paired >= 48 and beats_null:
                passed[pattern].append(seed)
            print(f"{pattern}, Seed {seed}: {paired}/{len(forward)} in beiden Welten korrekt")
    summary = {
        "revisions": REVISIONS["direct"],
        "passed_seeds": passed,
        "passed": {pattern: len(seeds) >= 2 for pattern, seeds in passed.items()},
        "stages": stages,
    }
    (output / "summary.json").write_text(json.dumps(summary, indent=2, allow_nan=False) + "\n")


def measure(output):
    output.mkdir(parents=True, exist_ok=False)
    with tempfile.TemporaryDirectory() as temporary:
        work = Path(temporary)
        sources(work, "direct")
        binary = build(work / "Nerva_Tokens", "active_information")
        with (output / "pairs.tsv").open("xb") as stream:
            subprocess.run([binary, "--balanced"], stdout=stream, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="directory for pair metrics and summary")
    parser.add_argument("--summarize", action="store_true", help="validate and summarize saved metrics")
    args = parser.parse_args()
    if not args.summarize:
        measure(args.output)
    summarize(args.output)
