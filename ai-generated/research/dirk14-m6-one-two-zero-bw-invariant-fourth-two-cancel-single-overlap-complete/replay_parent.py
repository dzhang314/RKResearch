from hashlib import sha256
from os import environ,pathsep
from pathlib import Path
from subprocess import check_output
from sys import argv
here=Path(__file__).resolve().parent
roots=tuple(Path(s) for s in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
pins=dict(row.split("\t") for row in (here/"PINNED.tsv").read_text().splitlines()[1:])
assert argv[1:] in ([],["direct"])
selected=("two-cancel-single-overlap-both-proper-complete","two-cancel-single-overlap-origin-head-complete","two-cancel-single-overlap-origin-canceled-proper-distinct-complete","two-cancel-single-overlap-origin-canceled-proper-shared-class-complete","two-cancel-single-overlap-origin-canceled-proper-shared-nonclass-no-local-core-first-mismatch","two-cancel-single-overlap-origin-canceled-proper-shared-nonclass-no-local-core-common-low","two-cancel-single-overlap-origin-canceled-proper-shared-nonclass-no-local-core-common-high","two-cancel-single-overlap-origin-canceled-proper-shared-nonclass-one-local-core-first-mismatch","two-cancel-single-overlap-origin-canceled-proper-shared-nonclass-one-local-core-common-low","two-cancel-single-overlap-origin-canceled-proper-shared-nonclass-one-local-core-fitted-high")
for tail in selected:
    n="dirk14-m6-one-two-zero-bw-invariant-fourth-"+tail
    q=next(r/n for r in roots if (r/n/"SHA256SUMS").is_file()
           and sha256((r/n/"SHA256SUMS").read_bytes()).hexdigest()==pins[n])
    assert check_output(["bash","replay.sh",*argv[1:]],cwd=q)==(q/"replay.txt").read_bytes()
    print(tail,"exact replay byte-matched")
