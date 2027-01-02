"""Small checks for E-39-E scoring, independent of Cargo and Git history."""
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

if __package__:
    from . import tokens
else:
    import tokens


class TokenTest(unittest.TestCase):
    def test_matched_assignment_does_not_imply_single_answers(self):
        row = tokens.Observation(3, -1, 2, 0.4, 1)
        self.assertTrue(row.correct("joint", 1))
        self.assertFalse(row.correct("raw", 1))
        self.assertTrue(row.correct("calibrated", 1))
        self.assertFalse(row.correct("calibrated", -1))

    def test_ties_and_reversal(self):
        tie = tokens.Observation(1, -1, 1, 0.7, 0)
        reverse = tokens.Observation(-1, -2, 0, 3, 0)
        for mode in ("raw", "calibrated", "joint"):
            self.assertFalse(tie.correct(mode, 1))
            self.assertFalse(tie.correct(mode, -1))
            self.assertTrue(reverse.correct(mode, -1))
            self.assertFalse(reverse.correct(mode, 1))

    def test_panels_must_be_complete_and_use_one_offset(self):
        with tempfile.TemporaryDirectory() as temp, patch.object(tokens, "SIZE", 1), \
                patch.object(tokens, "SEEDS", (113,)), patch.object(tokens, "STAGES", ("initial",)):
            path = Path(temp) / "rows.tsv"
            header = "arm\tseed\tstage\tfiller\tworld\tgap_a\tgap_b\tbias\tnll\tfull_hits\n"
            rows = [
                f"{arm}\t113\tinitial\t{i}\t{world}\t0\t0\t0\t1\t0\n"
                for arm in tokens.ARMS for world in tokens.WORLDS for i in [0, 1]
            ]
            path.write_text(header + "".join(rows))
            self.assertEqual(len(tokens.read_rows(path)), 8)
            for changed in (rows[:-1], rows + rows[:1],
                            [r.replace("\t0\t1\t0\n", "\t0.2\t1\t0\n")
                             if i in (0, 4) else r for i, r in enumerate(rows)]):
                path.write_text(header + "".join(changed))
                with self.assertRaises(ValueError):
                    tokens.read_rows(path)


if __name__ == "__main__":
    unittest.main()
