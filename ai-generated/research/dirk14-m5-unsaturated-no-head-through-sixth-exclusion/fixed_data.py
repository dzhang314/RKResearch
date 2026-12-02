"""Byte pin only the fixed Lobatto helpers from the earlier immutable packet."""
from hashlib import sha256
from pathlib import Path
import sys

P = Path(__file__).resolve().parent.parent / 'dirk14-m5-unsaturated-invisible-five-clean-exclusion'
PIN = {
    'replay.py': '523366919b2433da9d09848ee6474947464286128a3e62213de3858c44842886',
    'replay_flint.py': 'faf9b60825698a6dd899263a43d897add2b0a2a67d68f359e09deebc71504d66',
}
for file, digest in PIN.items():
    assert sha256((P/file).read_bytes()).hexdigest() == digest, file
sys.path.insert(0, str(P))
