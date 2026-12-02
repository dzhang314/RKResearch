from hashlib import sha256
from os import environ, pathsep
from pathlib import Path
from subprocess import check_output
from sys import argv

here=Path(__file__).resolve().parent
roots=tuple(Path(s) for s in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
name="dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-no-late-ghost-taps"
pins=dict(row.split("\t") for row in (here/"PINNED.tsv").read_text().splitlines()[1:])
assert argv[1:] in ([],["direct"])
q=next(r/name for r in roots if (r/name/"SHA256SUMS").is_file()
       and sha256((r/name/"SHA256SUMS").read_bytes()).hexdigest()==pins[name])
assert check_output(["bash","replay.sh",*argv[1:]],cwd=q)==(q/"replay.txt").read_bytes()
print("literal two/three-receiver ghost taps: exact replay byte-matched")
