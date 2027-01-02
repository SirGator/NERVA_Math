"""Regression tests for the D protocol, runnable without a VM or telemetry archive."""
from copy import deepcopy
from pathlib import Path
import tempfile
import unittest

if __package__:
    from . import sensory
else:
    import sensory


class SensoryTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = sensory.initial_bytes()
        cls.study = sensory.study(cls.data)

    def test_checkpoint_and_frozen_control(self):
        with self.assertRaises(ValueError):
            sensory.load_start(self.data + b"\n")
        self.assertEqual(self.study["initial_joint"], 10)
        phases = self.study["arms"]["frozen"]["phases"]
        self.assertTrue(all(phase["max_weight_drift"] == 0 for phase in phases.values()))
        self.assertEqual(phases["reversal"]["joint"], 1)

    def test_loss_and_recovery(self):
        for policy in ("active", "cycle"):
            skip = self.study["arms"][policy + "_skip"]["phases"]
            zero = self.study["arms"][policy + "_zero"]["phases"]
            self.assertEqual(skip["gap"]["max_weight_drift"], 0)
            self.assertEqual(skip["gap"]["joint"], 10)
            self.assertEqual(zero["gap"]["joint"], 1)
            for phase in ("restored", "reversal", "return"):
                self.assertEqual(skip[phase]["joint"], 10)
                self.assertEqual(zero[phase]["joint"], 10)

    def test_budget_and_provenance(self):
        with tempfile.TemporaryDirectory() as tmp:
            archive = Path(tmp) / "absent"
            row = sensory.report(self.study, "local", archive)
            self.assertEqual(row["desktop_reference"]["status"], "archive_unavailable")
            self.assertEqual(row["summary"]["presentations_per_arm"], 19968)
            corrupt = deepcopy(self.study)
            corrupt["arms"]["cycle_skip"]["phases"]["gap"]["selection_counts"][0] += 1
            with self.assertRaises(ValueError):
                sensory.report(corrupt, "local", archive)
            corrupt = deepcopy(self.study)
            corrupt["os"] = "host"
            with self.assertRaises(ValueError):
                sensory.report(corrupt, "debian_archive", archive)


if __name__ == "__main__":
    unittest.main()
