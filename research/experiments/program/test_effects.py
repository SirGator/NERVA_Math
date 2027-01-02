"""Verify the executed-action protocol, the no-progress arm and the saved fork."""

import unittest
from pathlib import Path
from unittest.mock import patch

if __package__:
    from . import effects, world
else:
    import effects
    import world


class Left:
    def __init__(self):
        self.samples = []
        self.seen = []

    def predict(self, symbols):
        self.seen.append(symbols)
        i = len(self.samples) % 4
        return dict(motor=1 if i in (1, 2) else 0, action=1, query=i < 3)

    def feedback(self, code, motor, progress=0):
        self.samples.append((code, motor, progress))


class EffectTest(unittest.TestCase):
    def test_trial_actions_move_and_never_receive_an_exit_label(self):
        for signal in (True, False):
            agent = Left()
            row = effects.episode(agent, [[0, 0], [1, 0]], [0, 2], 0, False, signal)
            self.assertEqual(agent.seen, [[0, 0], [1, 0]] * 12)
            delta = int(signal)
            self.assertEqual(agent.samples,
                             [(1, 0, delta), (4, 0, -delta), (1, 0, delta), (0, 0, 0)] * 6)
            self.assertEqual(row["forward"], 12)
            self.assertEqual(row["confident"], 12)
            self.assertEqual(row["confident_correct"], 6)
            self.assertEqual(row["queries"], 18)
            self.assertIsNone(row["first_lap"])

    def test_fork_uses_identical_changed_starts_and_preserves_input(self):
        seed, out = 401, Path("test")
        with patch.object(effects, "Session") as session:
            session.return_value.__enter__.side_effect = Left
            progress = effects.trial(None, out, seed, "progress")
            continued = effects.trial(None, out, seed, "continued")
            session.assert_called_with(None, seed, resume=out / "memory-401.json",
                                       save=out / "effects-401.json")
        self.assertNotIn("initial", continued["phases"])
        self.assertEqual(continued["phases"]["changed"], progress["phases"]["changed"])
        totals = effects.summarize([continued])["changed"]
        self.assertEqual(totals["steps"], 64 * world.STEPS)
        self.assertEqual(totals["last_steps"], 16 * world.STEPS)
        self.assertEqual(totals["last_confident"], 8 * world.STEPS)


if __name__ == "__main__":
    unittest.main()
