"""E-40 transport. No teacher signals are present in the prediction request."""
import json
import subprocess


class Session:
    def __init__(self, binary, seed, mode="full", *, resume=None, save=None):
        self.command = [binary, "--seed", str(seed), "--mode", mode]
        if resume is not None:
            self.command.extend(["--resume", resume])
        if save is not None:
            self.command.extend(["--save", save])
        self.pending = False
        self.tick = 0 if resume is None else None

    def __enter__(self):
        self.process = subprocess.Popen(self.command, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                        text=True, bufsize=1)
        return self

    def _send(self, payload):
        self.process.stdin.write(json.dumps(payload) + "\n")
        response = self.process.stdout.readline()
        if not response:
            raise RuntimeError(f"E-40 runtime terminated, status {self.process.wait()}")
        return json.loads(response)

    def predict(self, symbols):
        if self.pending:
            raise RuntimeError("an observation is still pending")
        record = self._send({"symbols": list(symbols)})
        if self.tick is not None and record["tick"] != self.tick + 1:
            raise ValueError("non-consecutive decision")
        self.tick = record["tick"]
        self.pending = True
        return record

    def feedback(self, code, motor, *, progress=0):
        if not self.pending:
            raise RuntimeError("expected a prediction first")
        record = self._send({"code": code, "motor": motor, "progress": progress})
        if record["tick"] != self.tick:
            raise ValueError("observation applied to the wrong decision")
        self.pending = False
        return record

    def __exit__(self, typ, value, traceback):
        if typ is not None or self.pending:
            self.process.terminate()
        self.process.stdin.close()
        self.process.stdout.close()
        code = self.process.wait()
        if typ is None and (code or self.pending):
            raise RuntimeError(f"unfinished E-40 session (status {code})")
