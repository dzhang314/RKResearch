"""Optional exact-state checkpoints for interval-cover DFS replays.

Set RK_INTERVAL_CHECKPOINT to a distinct local JSON path for each invocation.
Only resume files produced by a trusted run of exactly the same source and
arguments. A checkpoint is a progress artifact, not a portable proof.
"""
import hashlib
import json
import os
import sys
from fractions import Fraction
from pathlib import Path
import numpy as np


class CoverCheckpoint:
    def __init__(self, name):
        path = os.getenv("RK_INTERVAL_CHECKPOINT")
        self.path = Path(path) if path else None
        if self.path is None:
            return
        # All shared root enclosure and screening modules in this replay.
        base = Path(__file__).resolve().parent
        files = sorted(set(base.glob("check-dirk14-*.py")) |
                       set(base.glob("check-jacobi-*.py")) |
                       {Path(__file__).resolve(), Path(sys.argv[0]).resolve()})
        h = hashlib.sha256()
        for f in files:
            h.update(f.name.encode())
            h.update(hashlib.sha256(f.read_bytes()).digest())
        self.identity = [name, sys.argv[1:], h.hexdigest()]

    def load(self, stack, *counts):
        if self.path is None or not self.path.exists():
            return stack, *counts
        obj = json.loads(self.path.read_text())
        assert obj["identity"] == self.identity, "checkpoint source or arguments changed"
        stack = [(tuple(map(Fraction, b)), np.array(i, dtype=int), d)
                 for b, i, d in obj["stack"]]
        assert len(obj["counts"]) == len(counts)
        print("Resumed", self.path, obj["counts"], len(stack), flush=True)
        return stack, *obj["counts"]

    def save(self, stack, *counts, final=False):
        if self.path is None or (not final and counts[0] % 256):
            return
        data = {"identity": self.identity, "counts": counts,
                "stack": [(list(map(str, b)), i.tolist(), d) for b, i, d in stack]}
        temp = self.path.with_suffix(self.path.suffix + ".tmp")
        temp.write_text(json.dumps(data, separators=(",", ":")))
        temp.replace(self.path)
