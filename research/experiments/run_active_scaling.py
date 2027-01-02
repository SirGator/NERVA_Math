"""E-32. Run CPU experiments from pinned local Git objects, or recheck saved rows."""

import argparse
import csv
import io
import json
import math
import os
import shutil
import subprocess
import tarfile
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from statistics import mean

ROOT = Path(__file__).resolve().parents[3]
CORPUS = ROOT / "stuff/Messungen/token-text/gutenberg-prose"
ADAPTER = ROOT / "Nerva_Tokens/examples/active_information"
# The older token library reads the character archives. The later one has NeuralTokenModel.
REVISIONS = {
    "archive": {
        "NERVA": "ff9e408cc915f38a9aa2b95cb12b9c9c6f2b3c9e",
        "Nerva_Tokens": "627da2f9ec5c58a3e5a6c3ac1700fd844ee82eb6",
    },
    "direct": {
        "NERVA": "265b7d14b72a0b50e442571201e848e401a8cc87",
        "Nerva_Tokens": "a2f09f21a6709f14bf33c66d2b3ad801836c12b8",
    },
}
SIZES = {"archive": (3072,), "direct": (128, 512, 2048, 8192, 32768)}
DRAWS = (311, 312, 313)
FOLLOWUP = tuple(range(401, 411))
SEEDS = (17, 37, 91)
FIELDS = (
    "model neurons edges vocab draw seed arm labels tests nll_before hits_before "
    "nll hits pool0 pool2 pool3 chosen0 chosen2 chosen3 overlap learning_ms elapsed_ms"
).split()


def sources(work, kind):
    for name, revision in REVISIONS[kind].items():
        data = subprocess.check_output(
            ["git", "archive", revision, "Cargo.toml", "Cargo.lock", "src", "examples"],
            cwd=ROOT / name,
        )
        with tarfile.open(fileobj=io.BytesIO(data)) as archive:
            archive.extractall(work / name, filter="data")
    dest = work / "Nerva_Tokens/examples/active_information"
    dest.mkdir(exist_ok=True)
    shutil.copy(ADAPTER / "experiment.rs", dest)
    if kind == "archive":
        for name in ("main.rs", "archive.rs"):
            shutil.copy(ADAPTER / name, dest)
        shutil.copy(ROOT / "NERVA/examples/active_scale.rs", work / "NERVA/examples")
    else:
        shutil.copy(ADAPTER / "direct.rs", dest / "main.rs")
        shutil.copy(ADAPTER / "single.rs", dest)
        shutil.copy(ADAPTER / "balanced.rs", dest)


def build(repo, example, *options):
    target = repo / "target"
    for action in ("test", "build"):
        subprocess.run(
            ["cargo", action, "--release", "--offline", "--locked", "--example", example, *options],
            cwd=repo, env=dict(os.environ, CARGO_TARGET_DIR=str(target)), check=True,
        )
    return target / "release/examples" / example


def run_stage(workers, binary, corpus, folder, kind, size, strict, draws):
    command = [binary, *(["--disjoint"] if strict else []), corpus]
    if kind == "direct":
        command.append(str(size))
    print(folder.name, kind, size, flush=True)
    runs = [workers.submit(subprocess.check_output, [*command, str(d)]) for d in draws]
    for draw, run in zip(draws, runs):
        (folder / f"{kind}-{size}-{draw}.tsv").write_bytes(run.result())
    # Check all draws and budgets before advancing to the next size.
    read_stage(folder, kind, size, strict, draws)


def measure(output, corpus, jobs):
    output.mkdir(parents=True)
    (output / "disjoint").mkdir()
    (output / "followup").mkdir()
    with tempfile.TemporaryDirectory() as temp, ThreadPoolExecutor(jobs) as workers:
        for kind, sizes in SIZES.items():
            work = Path(temp) / kind
            sources(work, kind)
            if kind == "archive":
                network = build(work / "NERVA", "active_scale")
                with (output / "network.json").open("xb") as file:
                    subprocess.run([network], stdout=file, check=True)
            flags = ["--features", "checkpoint"] if kind == "archive" else []
            binary = build(work / "Nerva_Tokens", "active_information", *flags)
            for size in sizes:
                for strict in (False, True):
                    folder = output / "disjoint" if strict else output
                    run_stage(workers, binary, corpus, folder, kind, size, strict, DRAWS)
            if kind == "direct":
                run_stage(workers, binary, corpus, output / "followup", kind, 2048, True, FOLLOWUP)


def read_stage(folder, kind, size, strict, draws):
    arms = ["random", "active"] + (["distribution"] if strict else [])
    if kind == "archive":
        arms += [arm + "_pooled" for arm in arms]
    rows = {arm: [] for arm in arms}
    for draw in draws:
        path = folder / f"{kind}-{size}-{draw}.tsv"
        with path.open() as file:
            table = [dict(zip(FIELDS, line, strict=True)) for line in csv.reader(file, delimiter="\t")]
        index = {(r["arm"], int(r["seed"])): r for r in table}
        if len(index) != len(table) or set(index) != {(arm, seed) for arm in arms for seed in SEEDS}:
            raise ValueError(f"{path}: missing or duplicate members")
        for (arm, seed), row in index.items():
            base = index["random", seed]
            committee = index[arm, SEEDS[0]]
            edges = 73728 if kind == "archive" else 4 * size
            expected = (kind, str(size), str(edges), "47", str(draw))
            valid = (
                tuple(row[k] for k in FIELDS[:5]) == expected
                and row["labels"] == "32" and row["tests"] == "128"
                and all(row[k] == base[k] for k in ("nll_before", "hits_before"))
                and all(math.isfinite(float(row[k])) and float(row[k]) >= 0 for k in ("nll", "nll_before"))
                and all(0 <= int(row[k]) <= 128 for k in ("hits", "hits_before"))
                and all(row[k] == committee[k] for k in FIELDS[13:])
            )
            if arm in ("active", "distribution"):
                valid &= (
                    sum(int(row[k]) for k in FIELDS[13:16]) == 128
                    and sum(int(row[k]) for k in FIELDS[16:19]) == 32
                    and 0 <= int(row["overlap"]) <= 32
                    and all(0 <= int(row[f"chosen{i}"]) <= int(row[f"pool{i}"]) for i in "023")
                )
            if not valid:
                raise ValueError(f"{path}: invalid {arm} / {seed}")
            rows[arm].append(row)
    return rows


def metrics(rows):
    # The three members share selected samples and a single committee duration.
    committees = [r for r in rows if int(r["seed"]) == SEEDS[0]]
    draws = [r["draw"] for r in committees]
    result = {
        "nll_before": mean(float(r["nll_before"]) for r in rows),
        "nll": mean(float(r["nll"]) for r in rows),
        "nll_by_draw": {d: mean(float(r["nll"]) for r in rows if r["draw"] == d) for d in draws},
        "hits_before": sum(int(r["hits_before"]) for r in rows),
        "hits": sum(int(r["hits"]) for r in rows),
        "predictions": sum(int(r["tests"]) for r in rows),
    }
    if rows[0]["arm"] in ("active", "distribution"):
        result["overlap"] = sum(int(r["overlap"]) for r in committees)
        result["selected"] = sum(int(r["labels"]) for r in committees)
        result["pool_0_2_3"] = [sum(int(r["pool" + i]) for r in committees) for i in "023"]
    if rows[0]["learning_ms"] != "NA":
        result["committee_learning_ms"] = mean(float(r["learning_ms"]) for r in committees)
    return result


def summarize(output):
    network = json.loads((output / "network.json").read_text())
    weak = network["weak_ring"]
    if len(weak) != 27 or {(r["sensors"], r["seed"]) for r in weak} != {
        (4**n, s) for n in range(1, 10) for s in SEEDS
    }:
        raise ValueError("Incomplete network run")
    summary = {"revisions": REVISIONS, "strong": network["strong_ring_control"], "weak": {}}
    for size in sorted({r["sensors"] for r in weak}):
        stage = summary["weak"][size] = {}
        for policy in ("fixed", "visible_drive", "pair_gain"):
            runs = [r["policies"][policy] for r in weak if r["sensors"] == size]
            if any(r["full"]["correct"] != size or r["half"]["truth_excluded"] for r in runs):
                raise ValueError(f"Failed network stage {size} / {policy}")
            stage[policy] = {
                "half_correct": sum(r["half"]["correct"] for r in runs),
                "total": size * len(runs),
                "half_events": sum(r["half_events"] for r in runs),
                "full_events": sum(r["full_events"] for r in runs),
                "full_ms": sum(r["milliseconds"] for r in runs),
            }
    all_rows = []
    for split, folder, sizes_by_kind, draws in (
        ("primary", output, SIZES, DRAWS),
        ("disjoint", output / "disjoint", SIZES, DRAWS),
        ("followup", output / "followup", {"direct": (2048,)}, FOLLOWUP),
    ):
        summary[split] = {}
        for kind, sizes in sizes_by_kind.items():
            for size in sizes:
                arms = read_stage(folder, kind, size, split != "primary", draws)
                summary[split][f"{kind}-{size}"] = {arm: metrics(rows) for arm, rows in arms.items()}
                all_rows.extend(dict(split=split, **r) for rows in arms.values() for r in rows)
    with (output / "tokens.tsv").open("w", newline="") as file:
        writer = csv.DictWriter(file, ["split", *FIELDS], delimiter="\t", lineterminator="\n")
        writer.writeheader()
        writer.writerows(all_rows)
    (output / "summary.json").write_text(json.dumps(summary, indent=2, allow_nan=False) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="new directory, or existing measurements with --summarize")
    parser.add_argument("--corpus", type=Path, default=CORPUS)
    parser.add_argument("--jobs", type=int, default=3, choices=(1, 2, 3))
    parser.add_argument("--summarize", action="store_true", help="only validate and aggregate saved rows")
    args = parser.parse_args()
    if not args.summarize:
        measure(args.output, args.corpus.resolve(), args.jobs)
    summarize(args.output)
