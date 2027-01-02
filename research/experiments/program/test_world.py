"""Causality and scoring checks for the E-40 loop without a Rust build."""

import unittest

if __package__:
    from . import world
else:
    import world


class Script:
    def __init__(self, act):
        self.act = act
        self.seen = []
        self.samples = []

    def predict(self, symbols):
        assert len(self.seen) == len(self.samples)
        motor, query = self.act(len(self.seen), tuple(symbols))
        self.seen.append(symbols)
        return dict(motor=motor, query=query)

    def feedback(self, code, motor):
        self.samples.append((code, motor))


class WorldTest(unittest.TestCase):
    def test_balanced_map_and_paired_starts(self):
        for seed in world.SEEDS:
            beacons, colors, starts = world.layout(seed)
            self.assertEqual(sorted(beacons), [[a, b] for a in range(4) for b in range(4)])
            self.assertEqual(sorted(colors), sorted(list(range(4)) * 4))
            for block in range(0, 112, 16):
                self.assertEqual(sorted(starts[block:block + 16]), list(range(16)))
        self.assertEqual([world.forward_port(c, False) for c in range(4)], [1, 1, 2, 2])
        self.assertEqual([world.forward_port(c, True) for c in range(4)], [1, 2, 2, 1])

    def test_response_drives_next_beacon_and_queries_old_room(self):
        beacons = [[a, b] for a in range(4) for b in range(4)]
        colors = list(range(4)) * 4
        # Backwards from room zero, then abstain, conflict, forwards from 15.
        agent = Script(lambda t, s: ([2, 0, 3, 2][t % 4], t % 4 == 0))
        result = world.episode(agent, beacons, colors, 0, False)
        self.assertEqual(agent.seen, [[0, 0], [3, 3], [3, 3], [3, 3]] * 6)
        self.assertEqual(agent.samples, [(1, 1), (0, 0), (0, 0), (0, 0)] * 6)
        self.assertIsNone(result["first_lap"])
        self.assertEqual(result["stayed"], 12)

    def test_persistent_oracle_and_stale_policy(self):
        beacons, colors, _ = world.layout(42)
        code = dict(zip(map(tuple, beacons), colors, strict=True))
        initial = [1, 1, 2, 2]
        changed = [1, 2, 2, 1]
        oracle = Script(lambda t, s: ((initial if t < 48 * 24 else changed)[code[s]], False))
        scored = world.summarize([world.trial(oracle, 42)])
        self.assertEqual(scored["initial"]["laps"], 48)
        self.assertEqual(scored["changed"]["laps"], 64)
        self.assertEqual(scored["changed"]["first_16_perfect_end"], [16])
        self.assertEqual(oracle.samples, [(0, 0)] * (112 * 24))
        stale = Script(lambda t, s: (initial[code[s]], False))
        scored = world.summarize([world.trial(stale, 42)])
        self.assertEqual(scored["initial"]["laps"], 48)
        self.assertEqual(scored["changed"]["laps"], 0)
        self.assertEqual(scored["changed"]["first_16_perfect_end"], [None])


if __name__ == "__main__":
    unittest.main()
