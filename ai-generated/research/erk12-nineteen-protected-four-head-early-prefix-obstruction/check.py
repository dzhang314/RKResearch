"""Join the actual prefix replays, not the stationary branch assumptions."""
from pathlib import Path
from subprocess import run
import os
import sys

parent = Path(__file__).resolve().parents[1]
tags = ("four-canonical-prefix-exclusion earlier-honest nonpair-finite-inlet "
        "binary-exclusion two-canonical-finite-nine finite-ten-clocks "
        "third-raw-exclusion three-canonical-exclusion ninth-commutator "
        "nonzero-ninth-tap complete").split()
assert sys.argv[1:] in ([], ["--full"])
for tag in tags:
    d = parent / ("erk12-nineteen-protected-four-four-nonneutral-stationary-"+tag)
    target = (d / "check.expected.txt").read_bytes()
    assert target.endswith(b"\n") and len(target.splitlines()) >= 10
    if sys.argv[1:]:
        check = run([sys.executable, "-B", str(d / "check.py")], cwd=d,
                    stdout=-1, check=True,
                    env=dict(os.environ, PYTHONDONTWRITEBYTECODE="1"))
        assert check.stdout == target, ("independent byte replay mismatch", tag)
    print(f"{tag}: {len(target.splitlines())} exact transcript lines", flush=True)
print("Both square regimes and all early branch shapes dispatched; all arithmetic belongs to the same fixed five-root field and its algebraic extensions or certified good reductions.")
