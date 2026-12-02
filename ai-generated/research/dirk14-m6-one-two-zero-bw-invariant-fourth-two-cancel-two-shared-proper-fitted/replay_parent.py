from hashlib import sha256
from os import environ, pathsep
from pathlib import Path
from subprocess import check_output
from sys import argv

here = Path(__file__).resolve().parent
roots = tuple(Path(s) for s in environ.get("RK_M5_INPUT_ROOTS", str(here.parent)).split(pathsep))
name = "dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-disjoint-grade-five"
pins = dict(row.split("\t") for row in (here / "PINNED.tsv").read_text().splitlines()[1:])
assert argv[1:] in ([], ["direct"])
p = next(r / name for r in roots if (r / name / "SHA256SUMS").is_file()
         and sha256((r / name / "SHA256SUMS").read_bytes()).hexdigest() == pins[name])
raw = check_output(["python3", "-B", "gate.py", *argv[1:]], cwd=p)
expected = b"".join(x for x in (p / "replay.txt").read_bytes().splitlines(keepends=True)
                    if x.split(b" ", 1)[0].isdigit())
assert raw == expected and len(raw.splitlines()) == 4
print(raw.decode(), end="")
