"""E-33: run the single-model uncertainty experiment or summarize its saved rows."""

import argparse
import csv
import json
import math
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from statistics import mean

from run_active_scaling import REVISIONS, ROOT, build, sources


CORPUS = ROOT / "stuff/Messungen/token-text/gutenberg-scale"
TECHNICAL = ((128, (501, 502, 503)), (512, (501, 502, 503)))
PRIMARY = (2048, tuple(range(504, 514)))
SCALE_UP = (8192, (514, 515, 516))
SEEDS = (113, 157, 211)
ARMS = ("random", "high", "low", "committee", "replay")
FIELDS = (
    "neurons edges draw seed arm labels updates tests before prior_hits nll hits overlap screened "
    "learning_ms upper_loss lower_loss mean_u min_u max_u context_before context_after"
).split()
BASELINE = ("before", "prior_hits", "upper_loss", "lower_loss", "mean_u", "min_u", "max_u", "context_before")
NONNEGATIVE = ("before", "nll", "learning_ms", "upper_loss", "lower_loss", "mean_u", "min_u", "max_u")
FLOAT_FIELDS = (*NONNEGATIVE, "context_before", "context_after")
MAX_U = 46 / 47


def read_stage(folder, size, draws):
    rows = []
    members = {(arm, seed) for arm in ARMS for seed in SEEDS}
    for draw in draws:
        path = folder / f"{size}-{draw}.tsv"
        with path.open(newline="") as stream:
            try:
                table = [
                    {
                        field: value if field == "arm" else
                        float(value) if field in FLOAT_FIELDS else int(value)
                        for field, value in zip(FIELDS, line, strict=True)
                    }
                    for line in csv.reader(stream, delimiter="\t")
                ]
            except ValueError as exc:
                raise ValueError(f"{path}: invalid TSV row") from exc
        index = {(row["arm"], row["seed"]): row for row in table}
        if len(table) != len(members) or set(index) != members:
            raise ValueError(f"{path}: missing or duplicate arm/seed rows")
        for arm in ARMS:
            for seed in SEEDS:
                row = index[arm, seed]
                base = index["random", seed]
                committee = index["committee", SEEDS[0]]
                valid = (
                    (row["neurons"], row["edges"], row["draw"]) == (size, 4 * size, draw)
                    and (row["labels"], row["tests"]) == (32, 128)
                    and row["updates"] == (24 if arm == "replay" else 8)
                    and row["screened"] == {"high": 128, "low": 128, "committee": 384}.get(arm, 0)
                    and 0 <= row["overlap"] <= 32
                    and (arm not in ("random", "replay") or row["overlap"] == 32)
                    and all(row[name] == base[name] for name in BASELINE)
                    and all(math.isfinite(row[name]) for name in FLOAT_FIELDS)
                    and all(row[name] >= 0 for name in NONNEGATIVE)
                    and all(0 <= row[name] <= row["tests"] for name in ("prior_hits", "hits"))
                    and 0 <= row["min_u"] <= row["mean_u"] <= row["max_u"] <= MAX_U + 1e-6
                    and (arm != "committee" or all(
                        row[name] == committee[name] for name in ("learning_ms", "overlap")
                    ))
                )
                if not valid:
                    raise ValueError(f"{path}: invalid values for {arm} / seed {seed}")
                rows.append(row)
    return rows


def by_draw_seed(rows, value):
    values = {}
    for row in rows:
        values.setdefault(row["draw"], {})[row["seed"]] = value(row)
    return values


def stage_metrics(rows, draws):
    base = {(row["draw"], row["seed"]): row["nll"] for row in rows if row["arm"] == "random"}
    arms = {}
    for arm in ARMS:
        members = [row for row in rows if row["arm"] == arm]
        deltas = by_draw_seed(members, lambda row: row["nll"] - base[row["draw"], row["seed"]])
        times = by_draw_seed(members, lambda row: row["learning_ms"])
        # A committee row repeats the duration and screening count of the shared run.
        actual_runs = [row for row in members if arm != "committee" or row["seed"] == SEEDS[0]]
        total_by_draw = {
            draw: times[draw][SEEDS[0]] if arm == "committee" else sum(times[draw].values())
            for draw in draws
        }
        arms[arm] = {
            "nll_before": mean(row["before"] for row in members),
            "nll": mean(row["nll"] for row in members),
            "nll_by_draw_seed": by_draw_seed(members, lambda row: row["nll"]),
            "context_before": mean(row["context_before"] for row in members),
            "context_after": mean(row["context_after"] for row in members),
            "context_change": mean(row["context_after"] - row["context_before"] for row in members),
            "delta_nll_vs_random": {
                "mean": mean(delta for seeds in deltas.values() for delta in seeds.values()),
                "by_draw": {draw: mean(seeds.values()) for draw, seeds in deltas.items()},
                "by_seed": {seed: mean(deltas[draw][seed] for draw in draws) for seed in SEEDS},
                "by_draw_seed": deltas,
            },
            "hits_before": sum(row["prior_hits"] for row in members),
            "hits": sum(row["hits"] for row in members),
            "hits_by_draw_seed": by_draw_seed(members, lambda row: row["hits"]),
            "predictions": sum(row["tests"] for row in members),
            "updates_per_model_draw": members[0]["updates"],
            "overlap_mean_per_selection": mean(row["overlap"] for row in actual_runs),
            "overlap_total": sum(row["overlap"] for row in actual_runs),
            "labels_selected_total": sum(row["labels"] for row in actual_runs),
            "overlap_by_draw_seed": by_draw_seed(members, lambda row: row["overlap"]),
            "screened_total": sum(row["screened"] for row in actual_runs),
            "learning_ms_per_model_draw": None if arm == "committee" else
                mean(row["learning_ms"] for row in actual_runs),
            "learning_ms_by_draw_seed": None if arm == "committee" else times,
            "learning_ms_all_three_mean_per_draw": mean(total_by_draw.values()),
            "learning_ms_all_three_by_draw": total_by_draw,
        }

    baseline = [row for row in rows if row["arm"] == "random"]
    stratified = by_draw_seed(baseline, lambda row: {
        **{field: row[field] for field in ("upper_loss", "lower_loss", "mean_u", "min_u", "max_u")},
        "upper_minus_lower_loss": row["upper_loss"] - row["lower_loss"],
    })
    diagnostics = {field: mean(values[field] for seeds in stratified.values() for values in seeds.values())
                   for field in ("upper_loss", "lower_loss", "upper_minus_lower_loss", "mean_u")}
    diagnostics["min_u"] = min(row["min_u"] for row in baseline)
    diagnostics["max_u"] = max(row["max_u"] for row in baseline)
    diagnostics["by_draw_seed"] = stratified
    return {"draws": draws, "arms": arms, "u_diagnostics": diagnostics}


def technical_check(rows):
    changed = {
        arm: any(row["overlap"] < 32 for row in rows if row["arm"] == arm)
        for arm in ("high", "low", "committee")
    }
    return {"passed": changed["high"], "selection_differs_from_random": changed}


def primary_check(metrics):
    delta = metrics["arms"]["high"]["delta_nll_vs_random"]
    draws = sum(value < 0 for value in delta["by_draw"].values())
    seeds = sum(value < 0 for value in delta["by_seed"].values())
    return {
        "passed": delta["mean"] < 0 and draws >= 7 and seeds >= 2,
        "mean_delta_nll": delta["mean"],
        "benefiting_draws": draws,
        "total_draws": len(delta["by_draw"]),
        "benefiting_seeds": seeds,
        "total_seeds": len(delta["by_seed"]),
    }


def run_stage(workers, binary, corpus, folder, size, draws):
    print(f"E-33: {size} neurons, draws {draws[0]}–{draws[-1]}", flush=True)
    jobs = [
        workers.submit(subprocess.check_output, [binary, "--single", corpus, str(size), str(draw)])
        for draw in draws
    ]
    for draw, job in zip(draws, jobs, strict=True):
        data = job.result()
        with (folder / f"{size}-{draw}.tsv").open("xb") as file:
            file.write(data)
    return read_stage(folder, size, draws)


def measure(output, corpus, jobs):
    output.mkdir(parents=True, exist_ok=False)
    with tempfile.TemporaryDirectory() as temporary, ThreadPoolExecutor(jobs) as workers:
        work = Path(temporary)
        sources(work, "direct")
        binary = build(work / "Nerva_Tokens", "active_information")
        for size, draws in TECHNICAL:
            rows = run_stage(workers, binary, corpus, output, size, draws)
            if not technical_check(rows)["passed"]:
                raise ValueError(f"{size}: U high did not change selection relative to random")
        size, draws = PRIMARY
        rows = run_stage(workers, binary, corpus, output, size, draws)
        criterion = primary_check(stage_metrics(rows, draws))
        if criterion["passed"]:
            run_stage(workers, binary, corpus, output, *SCALE_UP)
        else:
            print("E-33 stops before 8192 because the primary criterion was missed.", flush=True)


def summarize(output):
    all_rows = []
    stages = {}
    technical = {}
    for size, draws in (*TECHNICAL, PRIMARY):
        rows = read_stage(output, size, draws)
        all_rows.extend(rows)
        stages[size] = stage_metrics(rows, draws)
        if (size, draws) in TECHNICAL:
            technical[size] = technical_check(rows)
            if not technical[size]["passed"]:
                raise ValueError(f"{size}: U high did not change selection relative to random")

    primary = primary_check(stages[PRIMARY[0]])
    size, draws = SCALE_UP
    has_scale_rows = any((output / f"{size}-{draw}.tsv").exists() for draw in draws)
    if has_scale_rows:
        if not primary["passed"]:
            raise ValueError("8192: measured despite missing the primary criterion")
        rows = read_stage(output, size, draws)
        all_rows.extend(rows)
        stages[size] = stage_metrics(rows, draws)
    summary = {
        "revisions": REVISIONS["direct"],
        "technical": technical,
        "primary": primary,
        "scale_up": "measured" if has_scale_rows else
            ("eligible_not_measured" if primary["passed"] else "not_eligible"),
        "stages": stages,
    }
    with (output / "tokens.tsv").open("w", newline="") as stream:
        writer = csv.DictWriter(stream, FIELDS, delimiter="\t", lineterminator="\n")
        writer.writeheader()
        writer.writerows(all_rows)
    (output / "summary.json").write_text(json.dumps(summary, indent=2, allow_nan=False) + "\n")
    return summary


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="new directory, or existing measurements with --summarize")
    parser.add_argument("--corpus", type=Path, default=CORPUS)
    parser.add_argument("--jobs", type=int, default=3)
    parser.add_argument("--summarize", action="store_true", help="only validate and aggregate saved rows")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    if not args.summarize:
        measure(args.output.resolve(), args.corpus.resolve(), args.jobs)
    report = summarize(args.output.resolve())
    primary = report["primary"]
    print(
        f"U high minus random {primary['mean_delta_nll']:+.6f} nat, "
        f"{primary['benefiting_draws']}/{primary['total_draws']} draws and "
        f"{primary['benefiting_seeds']}/{primary['total_seeds']} seeds improved."
    )
    print(args.output / "summary.json")
