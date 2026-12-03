from hashlib import sha256
from pathlib import Path
from subprocess import run
import sys

base=Path(__file__).resolve().parents[1]
leaves=[
 ("dirk14-order-six-cubic-reverse-rank-four-old","298530e896bb1b728f7912451c6d4871473954f6664986708637ec16d43bfe69"),
 ("dirk14-degree-eight-inactive-fixed-mark-cap","580e2763d75a9e622f8f109f1919d1708e4ccbf7ee3c5f345d87a23a5bd118b9"),
 ("dirk14-cubic-reverse-rank-four-first-clean-veto","f0322ea856ec3d14aa4aede02b005abfaf5e3c914eda69fb4d4d89d5bf4e6785"),
 ("dirk14-cubic-reverse-rank-seven-tenth-cap","372214aa7dce58c3f5b4f6955ae8c7243d9db0ecf43c3977992f42f8dc8d9f28"),
 ("dirk14-cubic-reverse-rank-six-m-scalar-tenth-cap","9d2f406efeec75dc7f8a69c20f4bb88d0c1c63fa9f4801b921bf4c443b9031c8"),
 ("dirk14-cubic-reverse-rank-six-m-zero-tenth-cap","24b26e408d8492121b04cd99aa36e85025793b56939b7c8575546c2cd549164f"),
]
for name,h in leaves:
    src=base/name
    manifest=src/"SHA256SUMS"
    assert sha256(manifest.read_bytes()).hexdigest()==h
    for ln in manifest.read_text().splitlines():
        digest,file=ln.split("  ",1)
        assert sha256((src/file).read_bytes()).hexdigest()==digest
    result=run([sys.executable,"-B",str(src/"replay.py")],capture_output=True,check=True)
    assert result.stdout==(src/"expected.txt").read_bytes()
    print(f"{name}: pinned bytes and exact replay.")
print("All first-clean and ninth-rank branches accounted for in the fixed disjoint cubic-emitter fold.")
