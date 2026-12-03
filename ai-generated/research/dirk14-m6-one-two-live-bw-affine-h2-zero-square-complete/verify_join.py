#!/usr/bin/env python3
"""Exact replay of the pinned new proof leaves."""
from pathlib import Path
from os import environ,pathsep
from sys import argv
from subprocess import check_output
from hashlib import sha256
here=Path(__file__).resolve().parent
A=dict(line.split("\t") for line in (here/"PINNED.tsv").read_text().splitlines()[1:])
assert argv[1:] in ([],["direct"])
dirs=environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep)
for n in ["dirk14-m6-one-two-live-bw-affine-h2-actual-sixth-diagonal-and-moments","dirk14-m6-one-two-live-bw-affine-h2-proper-seventh-exclusion","dirk14-m6-one-two-live-bw-affine-h2-charged-zero-seventh-exclusion","dirk14-m6-one-two-live-bw-affine-h2-regular-seventh-exclusion"]:
    folder=next(Path(r).resolve()/n for r in dirs
                if (Path(r)/n/"SHA256SUMS").is_file()
                and sha256((Path(r)/n/"SHA256SUMS").read_bytes()).hexdigest()==A[n])
    got=check_output(["bash",str(folder/"replay.sh"),*argv[1:]],cwd=folder)
    assert got==(folder/"replay.txt").read_bytes(),(n,sha256(got).hexdigest())
    print(n,sha256(got).hexdigest())
print("All three original seventh events excluded in the saturated escaping affine h=2 zero-square chart.")

