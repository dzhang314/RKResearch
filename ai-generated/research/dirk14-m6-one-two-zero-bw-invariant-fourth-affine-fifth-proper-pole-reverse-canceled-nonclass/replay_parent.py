from hashlib import sha256
from os import environ, pathsep
from pathlib import Path
from subprocess import check_output
from sys import argv
here=Path(__file__).resolve().parent
roots=tuple(Path(s) for s in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
pins=dict(row.split("\t") for row in (here/"PINNED.tsv").read_text().splitlines()[1:])
assert argv[1:] in ([],["direct"])
n="dirk14-m6-one-two-zero-bw-invariant-fourth-affine-fifth-proper-pole-reverse-canceled-class"
q=next(r/n for r in roots if (r/n/"SHA256SUMS").exists() and
       sha256((r/n/"SHA256SUMS").read_bytes()).hexdigest()==pins[n])
assert check_output(["bash","replay.sh",*argv[1:]],cwd=q)==(q/"replay.txt").read_bytes()
print("existing cofactor, high and grade-nine arithmetic: exact replay byte-matched")
