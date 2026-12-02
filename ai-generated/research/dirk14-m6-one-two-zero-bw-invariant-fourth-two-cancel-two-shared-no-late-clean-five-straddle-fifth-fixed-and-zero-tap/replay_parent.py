from hashlib import sha256
from os import environ, pathsep
from pathlib import Path
from subprocess import check_output
from sys import argv
here=Path(__file__).resolve().parent
roots=tuple(Path(s) for s in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
assert argv[1:] in ([],["direct"])
for line in (here/"PINNED.tsv").read_text().splitlines()[1:]:
    n,digest=line.split("\t")
    d=next(r/n for r in roots if (r/n/"SHA256SUMS").is_file() and
           sha256((r/n/"SHA256SUMS").read_bytes()).hexdigest()==digest)
    assert check_output(["bash","replay.sh",*argv[1:]],cwd=d)==(d/"replay.txt").read_bytes()
    print(n,"exact replay byte-matched")
