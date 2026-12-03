#!/usr/bin/env python3
"""Dispatch exact all-live repeated printed-share cases."""
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

root=Path(__file__).resolve().parent.parent
base="dirk14-degree-seven-two-off-repeated-printed-"
for suffix, sha in (
    ("return-after-one-cap","0fb163d210ff3470a69ddcb533c30ef53229b379ca5c2a5546a92bc4d1a8e93e"),
    ("later-return-cap","0e9f8ca692c4adc055ba0dc1c0a1e80d4c220b708e42783f1987951ae057e89e"),
):
    path=root/(base+suffix)
    m=(path/"SHA256SUMS").read_bytes()
    assert sha256(m).hexdigest()==sha
    seen=set()
    for line in m.decode().splitlines():
        dig, name=line.split("  ")
        assert Path(name).name==name and name not in seen
        assert sha256((path/name).read_bytes()).hexdigest()==dig
        seen.add(name)
    assert seen=={"README.md","replay.py","expected.txt"}
    r=subprocess.run([sys.executable,"-B",str(path/"replay.py")],
                     check=True,cwd=path,capture_output=True)
    assert r.stdout==(path/"expected.txt").read_bytes() and not r.stderr
print("All live repeated-printed cases are dispatched; both original scalar replays match.")
