from hashlib import sha256
from os import environ,pathsep
from pathlib import Path
from subprocess import check_output
from sys import argv

here=Path(__file__).resolve().parent
roots=tuple(Path(s) for s in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
pins=dict(row.split("\t") for row in (here/"PINNED.tsv").read_text().splitlines()[1:])
assert argv[1:] in ([],["direct"])
# The three remaining proper-pole leaves below cover the headed, fixed,
# offgrid and class gate replays transitively, without re-running them separately.
for tail in ("constant-fifth-three-cancel-low-overlap",
             "affine-fifth-three-cancel-nonpole",
             "affine-fifth-origin-pole-exclusion",
             "affine-fifth-proper-pole-reverse-origin",
             "affine-fifth-proper-pole-reverse-canceled-nonclass",
             "affine-fifth-proper-pole-reverse-shared"):
    n="dirk14-m6-one-two-zero-bw-invariant-fourth-"+tail
    q=next(r/n for r in roots if (r/n/"SHA256SUMS").is_file()
           and sha256((r/n/"SHA256SUMS").read_bytes()).hexdigest()==pins[n])
    assert check_output(["bash","replay.sh",*argv[1:]],cwd=q)==(q/"replay.txt").read_bytes()
    print(tail,"exact replay byte-matched")
