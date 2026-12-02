from hashlib import sha256
from os import environ, pathsep
from pathlib import Path
from subprocess import check_output
from sys import argv
here=Path(__file__).resolve().parent
roots=tuple(Path(x).resolve() for x in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
pins=dict(line.split("\t") for line in (here/"PINNED.tsv").read_text().splitlines()[1:])
assert argv[1:] in ([],["direct"])
for name in ("dirk14-m6-one-two-live-bw-saturated-nonlocal-support",
             "dirk14-m6-one-two-zero-bw-h3-saturated-complete"):
    p=next(r/name for r in roots if (r/name/"SHA256SUMS").exists() and
           sha256((r/name/"SHA256SUMS").read_bytes()).hexdigest()==pins[name])
    out=check_output(["bash","replay.sh",*argv[1:]],cwd=p,
        env={**environ,"RK_M5_INPUT_ROOTS":pathsep.join(map(str,roots))})
    assert out==(p/"replay.txt").read_bytes(),name
    print(f"{name}: exact replay byte-matched")
