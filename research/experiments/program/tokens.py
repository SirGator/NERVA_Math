"""E-39 track E. Balanced paired cues, missing evidence and reversal on CPU."""
import argparse
import csv
import json
import math
import shutil
import subprocess
import sys
import tempfile
from itertools import product
from pathlib import Path
from statistics import mean
from typing import NamedTuple

# Reuse the exact E-34 archives, independent of in-progress token changes.
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from run_active_scaling import ADAPTER, REVISIONS, build, sources

ARMS = ("ordinary", "contrast")
SEEDS = (113, 157, 211)
WORLDS = ("forward", "reverse")
STAGES = ("initial", "null", "early", "acquired", "unlabeled",
          "neutral", "outlier", "reversal", "relearned")
PANELS = ("pilot", "fresh")
SIZE = 64


class Observation(NamedTuple):
    a: float
    b: float
    bias: float
    nll: float
    full_hits: int

    def correct(self, mode, sign):
        """Oriented to original labels except during reversal."""
        if mode == "joint":
            return sign * (self.a + self.b) > 0
        offset = self.bias if mode == "calibrated" else 0
        return sign * (self.a - offset) > 0 and sign * (self.b + offset) > 0


def read_rows(path):
    data = {}
    with path.open(newline="") as stream:
        for row in csv.DictReader(stream, delimiter="\t"):
            key = row["arm"], int(row["seed"]), row["stage"], int(row["filler"]), row["world"]
            result = Observation(*(float(row[k]) for k in ("gap_a", "gap_b", "bias", "nll")),
                                 int(row["full_hits"]))
            if (key in data or not all(map(math.isfinite, result)) or result.nll < 0
                    or not 0 <= result.full_hits <= 2):
                raise ValueError(f"invalid or duplicate token record {key}")
            data[key] = result
    ids = range(SIZE * len(PANELS))
    if data.keys() != set(product(ARMS, SEEDS, STAGES, ids, WORLDS)):
        raise ValueError("unexpected token panel or incomplete run")
    for seed, filler, world in product(SEEDS, ids, WORLDS):
        if data["ordinary", seed, "initial", filler, world] != data["contrast", seed, "initial", filler, world]:
            raise ValueError("the arms did not start from the same model")
    for arm, seed, stage in product(ARMS, SEEDS, STAGES):
        for world in WORLDS:
            if len({data[arm, seed, stage, i, world].bias for i in ids}) != 1:
                raise ValueError("test-dependent calibration")
        if stage in ("initial", "null"):
            for i in ids:
                a, b = [data[arm, seed, stage, i, w] for w in WORLDS]
                if (a.a, a.b, a.bias) != (-b.a, -b.b, -b.bias):
                    raise ValueError("asymmetric null control")
    return data


def summarize(path):
    data = read_rows(path)
    records, summary = [], {"pairs_per_panel": SIZE * len(SEEDS)}
    for arm in ARMS:
        summary[arm] = {}
        for panel_id, panel in enumerate(PANELS):
            ids = range(SIZE * panel_id, SIZE * (panel_id + 1))
            for stage in STAGES:
                sign = -1 if stage == "reversal" else 1
                rows = [[data[arm, seed, stage, i, w] for w in WORLDS]
                        for seed, i in product(SEEDS, ids)]
                record = {"arm": arm, "panel": panel, "stage": stage, "pairs": len(rows)}
                for mode in ("raw", "calibrated", "joint"):
                    hits = [all(r.correct(mode, sign) for r in pair) for pair in rows]
                    record[mode] = sum(hits)
                    record[mode + "_by_seed"] = [
                        sum(hits[i:i + SIZE]) for i in range(0, len(hits), SIZE)
                    ]
                flat = [r for pair in rows for r in pair]
                record.update({
                    "original_mean_margin": mean((r.a + r.b) / 2 for r in flat),
                    "original_nll": mean(r.nll for r in flat),
                    "original_hits_47": sum(r.full_hits for r in flat),
                    "total_47": 2 * len(flat),
                    "identical_to_acquired": sum(
                        data[arm, s, stage, i, w] == data[arm, s, "acquired", i, w]
                        for s, i, w in product(SEEDS, ids, WORLDS)
                    ),
                })
                records.append(record)
                if panel == "fresh":
                    summary[arm][stage] = {k: record[k] for k in ("raw", "calibrated", "joint")}
            if panel == "fresh":
                summary[arm]["unlabeled_unchanged"] = all(
                    data[arm, s, "acquired", i, w] == data[arm, s, "unlabeled", i, w]
                    for s, i, w in product(SEEDS, ids, WORLDS)
                )
    return {
        "track": "E", "status": "ok", "summary": summary,
        "source": {"git": REVISIONS["direct"], "adapter": "Nerva_Tokens/examples/active_information/retention.rs"},
        "seeds": SEEDS, "cells": 128, "edges": 512, "vocabulary": 47,
        "train_labels": 384, "early_labels": 32, "outlier_labels": 4,
        "filler_seed": 3901, "raw_rows": len(data), "primary": "raw",
        "summary_panel": "fresh", "records": records,
    }


def run(out, raw=None):
    out.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        sources(work, "direct")
        repo = work / "Nerva_Tokens"
        shutil.copyfile(ADAPTER / "retention.rs", repo / "examples/active_information/main.rs")
        binary = build(repo, "active_information")
        rows = work / "rows.tsv"
        with rows.open("wb") as stream:
            subprocess.run([binary], check=True, stdout=stream)
        report = summarize(rows)
        if raw:
            raw.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(rows, raw)
    out.write_text(json.dumps(report, indent=2, allow_nan=False) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--raw", type=Path, help="optionally save per-filler TSV")
    args = parser.parse_args()
    if args.raw and args.out.resolve() == args.raw.resolve():
        parser.error("--out and --raw must be different files")
    run(args.out, args.raw)
