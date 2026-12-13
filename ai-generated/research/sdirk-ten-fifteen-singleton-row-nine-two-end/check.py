"""Exact endpoint guard, reusing the pinned companion's arithmetic."""
import hashlib
from pathlib import Path
import re
import subprocess
import sys

if not __debug__:
    raise RuntimeError('Run without Python optimization')
companion = Path(sys.argv[1])
here = Path(__file__).resolve().parent
expected_manifest, name = (here/'BASE-SHA256SUMS').read_text().split()
manifest = (companion/name).read_bytes()
assert hashlib.sha256(manifest).hexdigest() == expected_manifest
for line in manifest.decode().splitlines():
    h, file = line.split()
    assert hashlib.sha256((companion/file).read_bytes()).hexdigest() == h
replay = subprocess.check_output([sys.executable, '-B', str(companion/'check.py')])
assert replay == (companion/'exact-replay.log').read_bytes()

p = 0
counts = {}
for line in replay.decode().splitlines():
    if line.startswith('split prime '):
        p = int(line.split()[-1])
        assert p not in counts and p in (269, 1997)
        counts[p] = 0
    elif line.lstrip().startswith('a='):
        a,gamma,R0,R1,_ = map(int, re.findall(r'=(\s*\d+)', line))
        residue = ((4*gamma-1)*R0-gamma*R1) % p
        assert residue
        counts[p] += 1
        print(f'prime={p:4d} a={a:4d} terminal guard={residue:4d}')
assert counts == {269:5, 1997:5}
print('PASS: the last normalized clock differs from the fourth singleton.')
