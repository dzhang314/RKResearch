#!/usr/bin/env python3
"""Re-run each exact endpoint of the scoped h3 dispatcher."""
from pathlib import Path
from os import environ,pathsep
from sys import argv
from subprocess import check_output
from hashlib import sha256
here=Path(__file__).resolve().parent
A=dict(x.split("\t") for x in (here/"PINNED.tsv").read_text().splitlines()[1:])
assert argv[1:] in ([],["direct"])
dirs=environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep)
leaves=(
    "dirk14-m6-one-two-live-bw-local-saturated-h3-no-unit-fourth-to-fifth",
    "dirk14-m6-one-two-live-bw-local-saturated-h3-neutral-pole-fifth",
    "dirk14-m6-one-two-live-bw-local-saturated-h3-regular-fifth-exclusion",
)
for n in leaves:
    folder=next(Path(r).resolve()/n for r in dirs
                if (Path(r)/n/"SHA256SUMS").is_file()
                and sha256((Path(r)/n/"SHA256SUMS").read_bytes()).hexdigest()==A[n])
    v=check_output(["bash",str(folder/"replay.sh"),*argv[1:]],cwd=folder)
    truth=(folder/"replay.txt").read_bytes()
    assert v==truth,(n,sha256(v).hexdigest())
    print(n,sha256(v).hexdigest())
print("Both actual fifth cases excluded under the original saturated local h=3 zero-square hypotheses.")
