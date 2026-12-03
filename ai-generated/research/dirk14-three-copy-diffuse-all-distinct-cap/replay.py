from hashlib import sha256
from pathlib import Path
from subprocess import check_output
from sys import argv, executable

root=Path(argv[1]) if len(argv)>1 else Path(__file__).resolve().parents[1]
PINS=[
    ("forced-rank-four-flags", "64a74012402be18a360475fbdc6d322d340e520834025cfabdaa74740ed6d0e3"),
    ("diffuse-erased-third-sixth-cap", "8318d9ec63825ddad743b1cfce4bc51d474e67d277348b7378dbf29702c8c855"),
    ("diffuse-third-pole-cap", "9708a965813f300bc0b5f0c4a49ded190a2c44daf229bced54503571c4ba7991"),
    ("diffuse-fourth-leading-cap", "b9df243e8a5a1334959834f44eee016d0cffc77b3cab451b0f86f1bb434757bb"),
    ("diffuse-generic-regular-sixth-cap", "6f853dde3338bb10305ef870b68ed036dd3a1e8451c3728aba995e7dccd5d9a2"),
    ("diffuse-regular-erased-fourth-cap", "a270d94162b72d7ca15d6cf4509cbe82c561a4840f3267942c963e5867c452e1"),
    ("diffuse-projective-double-pole-cap", "acb1ff9c73d2a8f9bc67a8577e232e4f841bdb88e7acef42ad4c70fb0872cc5a"),
    ("diffuse-matched-double-pole-cap", "7cef55b18dbccbeb75842e875d6e9dece1d000e44c2fd19368b1c193c834541c"),
    ("diffuse-fourth-v7-polar-cap", "41421b9cbfce7adf3ca7fc2f14360169a606cdfdc01a258a64b0aa80dc3f5149"),
    ("diffuse-common-pole-factor-cap", "9fc83fe52fa9e30d2341bfda56c65382cb2201da3d492e4e4e2b8e484696adda"),
    ("diffuse-intersected-pole-factors-cap", "f2ccd48a8c301d16e42cefc6657c861ce338f6ac3359ec1020c0c8f2f6e4f723"),
]
for name,digest in PINS:
    d=root/("dirk14-three-copy-"+name)
    m=(d/"SHA256SUMS").read_bytes()
    assert sha256(m).hexdigest()==digest,name
    for line in m.decode().splitlines():
        h,n=line.split()
        assert sha256((d/n).read_bytes()).hexdigest()==h,(name,n)
    out=check_output([executable,"-B","replay.py"],cwd=d)
    assert out==(d/"expected.txt").read_bytes(),name
    print(name+": exact match")
print("All distinct clocks: the structural, live, erased, and double-pole branches are covered.")
