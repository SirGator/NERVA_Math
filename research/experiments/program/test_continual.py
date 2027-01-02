"""E-40 protocol checks independent of network performance."""
from collections import Counter
import unittest

if __package__:
    from . import continual as c
else:
    import continual as c


class AlwaysAsk:
    def __init__(self):
        self.tick = 0

    def predict(self, symbols):
        self.tick += 1
        return dict(motor=0, code=0, query=True, audit=False)

    def feedback(self, code, motor):
        return dict(tick=self.tick, state={}, spikes=0)


class ProgramTest(unittest.TestCase):
    def test_order_and_frequency(self):
        for seed in c.SEEDS:
            panel = {}
            for key, name, epoch, rows in c.schedule(seed, 0):
                self.assertEqual(len(set(r.symbols[-2:] for r in rows)), len(rows))
                self.assertEqual(Counter(r.port for r in rows), {1:len(rows)//2, 2:len(rows)//2})
                if not epoch:
                    panel[name] = {r.room:r for r in rows}
            reference = panel["new_pairs"]
            new = {i for i, r in reference.items() if r.new}
            self.assertEqual(new, set(reference) - set(panel["initial"]))
            self.assertEqual(len(new), 8)
            for i, r in reference.items():
                changed = panel["sender"][i]
                self.assertEqual(changed.color == r.color, r.stable)
                self.assertEqual(changed.color, panel["motor"][i].color)
                self.assertEqual(r.color, panel["return"][i].color)

    def test_unavailable_outlier_and_transfer(self):
        sample = c.Sample((0, 1), 8, True, False, 2, 1)
        seen = set()
        self.assertEqual(c.observation("outlier", sample, False, seen), (0, 0))
        self.assertFalse(seen)
        self.assertEqual(c.observation("outlier", sample, True, seen), (8, 1))
        self.assertEqual(c.observation("outlier", sample, True, seen), (2, 1))
        self.assertEqual(c.observation("outage", sample, True, seen), (0, 0))
        self.assertEqual(c.observation("new_pairs", sample, True, seen), (2, 0))

    def test_summary_separates_requests_from_arrivals(self):
        rows, tape = c.stream(AlwaysAsk(), 401, "full")
        self.assertEqual(len(rows), len(tape))
        result = c.summarize(rows + rows)
        self.assertEqual(result["initial"]["tail"]["steps"], 128)
        self.assertEqual(result["new_pairs"]["total"]["motor_reports"], 0)
        self.assertEqual(result["outage"]["total"]["requests"], 512)
        self.assertEqual(result["outage"]["total"]["reports"], 0)
        self.assertEqual(rows[-1]["tick"], 3680)
        self.assertEqual(c.stream(AlwaysAsk(), 401, "ungated", matched=tape)[1], tape)

    def test_stream_cannot_send_targets_early(self):
        agent = c.Session("unused", 3)
        sent = []
        agent._send = lambda msg: sent.append(msg) or dict(tick=1)
        with self.assertRaises(RuntimeError):
            agent.feedback(0, 0)
        agent.predict([2, 3])
        with self.assertRaises(RuntimeError):
            agent.predict([2, 0])
        agent.feedback(1, 0, progress=-1)
        self.assertEqual(sent, [{"symbols":[2,3]}, {"code":1, "motor":0, "progress":-1}])


if __name__ == "__main__":
    unittest.main()
