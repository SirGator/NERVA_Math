"""Check the E-39 grid and paired comparisons without launching external jobs."""
from itertools import product
import unittest

if __package__:
    from . import run
else:
    import run


# Fixture for the five-column interface of Plan.lean.
TABLE = "\n".join(
    f"{model} {c} {p} {c if model in 'DF' else 2} {p if model in 'EF' else 2}"
    for model, c, p in product("ABCDEF", (2, 4), (2, 4))
)
UNITS = {"single": 1, "isolated": 4, "ring4": 4, "ring12": 12, "ring24": 24}


def trial(config, topology, seed, score=0.5):
    units = UNITS[topology]
    return {
        "request": run.command(config, topology, seed),
        "metrics": {
            "initial_weight_quarters": [2, 3, 3, 2] * units,
            "mapping": [seed % 2] * units,
            "edges": units * (24 if topology.startswith("ring") else 22),
            "cells": units * 10,
            "acquisition_curve": [score] * 8,
            "reversal_curve": [score] * 12,
            "selection_score": score,
            "gap_drift": 0,
            "transfer": None if topology == "single" else 0,
            **dict.fromkeys(run.OBJECTIVES, score),
        },
    }


class GridTest(unittest.TestCase):
    def test_aliases_and_independent_axes(self):
        projection, effective = run.decode(TABLE)
        self.assertEqual(len(projection), 24)
        self.assertEqual(len(effective), 11)
        self.assertEqual([sum(c[0] == m for c in effective) for m in "ABCDEF"],
                         [1, 1, 1, 2, 2, 4])
        for (m, c, p), key in projection.items():
            self.assertEqual(key, (m, c if m in "DF" else 2, p if m in "EF" else 2))
            self.assertEqual(projection[key], key)
        self.assertEqual(set(run.TOPOLOGIES), set(UNITS))
        self.assertEqual(run.DISCOVERY, (101, 103, 107))
        self.assertEqual(run.HOLDOUT, (109, 113, 127, 131, 137, 139, 149))
        self.assertTrue(set(run.DISCOVERY).isdisjoint(run.HOLDOUT))
        seeds = run.DISCOVERY + run.HOLDOUT
        self.assertNotIn(97, seeds)
        for settings, size in [(projection, 1200), (effective, 550)]:
            keys = {run.command(*args) for args in product(settings, run.TOPOLOGIES, seeds)}
            self.assertEqual(len(keys), size)

    def test_bad_projection_table(self):
        first, _, tail = TABLE.partition("\n")
        for table in ("", tail, TABLE + "\n" + first,
                      TABLE.replace("F 2 2 2 2", "F 2 2 4 2"),
                      TABLE.replace("F 2 2 2 2", "F 2 2 2 3")):
            with self.subTest(first_line=table[:9]), self.assertRaises(ValueError):
                run.decode(table)

    def test_one_winner_per_model_and_lexicographic_ties(self):
        _, configs = run.decode(TABLE)
        configs.reverse()
        rows = [trial(c, t, s) for c, t, s in product(configs, UNITS, run.DISCOVERY)]
        self.assertEqual(run.choose(rows, configs), [(m, 2, 2) for m in "ABCDEF"])
        # Both mixed F configurations improve at the same single site.
        # The mean breaks the previous tie, then the smaller c wins.
        for r in rows:
            if r["request"] in ("F 2 4 ring24 107", "F 4 2 ring24 107", "D 4 2 isolated 103"):
                r["metrics"]["selection_score"] = 1.0
        self.assertEqual(run.choose(rows, configs)[3:], [("D", 4, 2), ("E", 2, 2), ("F", 2, 4)])


class PairedTest(unittest.TestCase):
    def setUp(self):
        self.configs = [("B", 2, 2), ("F", 4, 4)]
        self.rows = [trial(*args) for args in product(self.configs, UNITS, run.DISCOVERY)]

    def validate(self, rows):
        run.validate(rows, self.configs, run.DISCOVERY)

    def test_complete_pairs_required(self):
        self.validate(self.rows)
        for rows in ([], self.rows[:-1], self.rows[:-1] + self.rows[:1],
                     self.rows[:-1] + [trial(self.configs[-1], "ring24", run.HOLDOUT[0])]):
            with self.subTest(count=len(rows)), self.assertRaises(ValueError):
                self.validate(rows)

    def test_different_starting_conditions_fail(self):
        for key, changed in [("initial_weight_quarters", [3, 3, 3, 2]),
                             ("mapping", [0]), ("edges", 24)]:
            with self.subTest(key=key), self.assertRaises(ValueError):
                first = self.rows[0]
                self.validate([{**first, "metrics": {**first["metrics"], key: changed}},
                               *self.rows[1:]])

    def test_invalid_measurements_fail(self):
        idx = next(i for i, r in enumerate(self.rows) if r["request"] == "F 4 4 isolated 101")
        for key, bad in [("selection_score", 0.4), ("selection_score", float("nan")),
                         ("gap_drift", 1), ("cells", 10), ("transfer", 1.0),
                         ("acquisition_curve", [0.5] * 7), ("reversal_curve", [0.5] * 11)]:
            rows = self.rows.copy()
            rows[idx] = {**rows[idx], "metrics": {**rows[idx]["metrics"], key: bad}}
            with self.subTest(key=key), self.assertRaises(ValueError):
                self.validate(rows)


if __name__ == "__main__":
    unittest.main()
