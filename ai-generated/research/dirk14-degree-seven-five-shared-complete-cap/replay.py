#!/usr/bin/env python3
"""Verify all immutable DIRK14 five-proper-shared dispatch leaves."""
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

here=Path(__file__).resolve().parent.parent
leaves=(
    ("first-off-timing",
     "e5200c7fd35ac57b6aa10b159d5ab6fcf9d04cf15268fbd512c156cea24f979f"),
    ("fifth-free-cap",
     "cd42273b1797b46fa6dbf14e1ec471eda79c8237f27bc2d494a0172ff0ae592f"),
    ("usable-donor-lemma",
     "ac8565985b930a520e7d0610077c7c78faf984d7a329c173d0c395777ebde728"),
    ("erased-third-quartic-cap",
     "e84e1b551b73f670c2b64c6076f70916172352506dfe174376ac6b8fc34ce8f6"),
    ("localized-first-transfer-cap",
     "6d919492e345444f25d4bb77e4010a2ada89473697b18117b12f32e0f94537d6"),
    ("erased-fourth-cap",
     "9d120c76da6e2a8ffe1b3094129341a23da730ea8ea2d56cd32813114d601b02"),
    ("erased-fifth-cap",
     "c02b4eaaceb8cd028d71a90250b532bdece4747778401b46c3096ce63363d3f2"),
    ("middle-free-cap",
     "4e4cc3d883052b9cb3e2f7c3f526095a9cc46006b8655e655bc232d5d4bdc14b"),
    ("first-free-cap",
     "365cd81e087a232d057606276feebf4a981705094fb144d9b68842ae9fd7c600"),
)
assert len(leaves)==9
for leaf, expected_hash in leaves:
    path=here/("dirk14-degree-seven-five-shared-"+leaf)
    manifest=(path/"SHA256SUMS").read_bytes()
    assert sha256(manifest).hexdigest()==expected_hash
    members={}
    for line in manifest.decode().splitlines():
        h, name=line.split("  ")
        assert name not in members and Path(name).name==name
        members[name]=h
        assert sha256((path/name).read_bytes()).hexdigest()==h
    assert set(members)=={"README.md","replay.py","expected.txt"}
    got=subprocess.run([sys.executable,"-B",str(path/"replay.py")],cwd=path,
                       capture_output=True,check=True)
    assert got.stdout==(path/"expected.txt").read_bytes(),leaf
    assert not got.stderr,(leaf,got.stderr)
print("All nine exact five-shared prerequisites replayed; all localized, erased, and fully live branches are covered.")
