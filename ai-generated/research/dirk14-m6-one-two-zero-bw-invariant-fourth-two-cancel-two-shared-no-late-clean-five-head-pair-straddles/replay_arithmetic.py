"""Replay the direct fixed five-mark arithmetic without re-transferring its old scope."""
from pathlib import Path
from hashlib import sha256
from os import environ,pathsep
from sys import argv
from subprocess import check_output
here=Path(__file__).resolve().parent
roots=tuple(Path(s) for s in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
pins=dict(line.split("\t") for line in (here/"PINNED.tsv").read_text().splitlines()[1:])
matches=[(n,h) for n,h in pins.items() if n.endswith("-second-zero-diagonal")]
assert len(matches)==1
n,h=matches[0]
fol=next(r/n for r in roots if (r/n/"SHA256SUMS").is_file()
         and sha256((r/n/"SHA256SUMS").read_bytes()).hexdigest()==h)
assert argv[1:] in ([],["direct"])
out=check_output(["python3","-B","gate.py",*argv[1:]],cwd=fol).decode().splitlines()
receipt=(fol/"replay.txt").read_text().splitlines()
assert len(out)==4
assert all(s in receipt for s in out)
for s in out: print(s)
