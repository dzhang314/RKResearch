from hashlib import sha256
from os import environ, pathsep
from pathlib import Path
from subprocess import check_output
from sys import argv

here = Path(__file__).resolve().parent
roots = tuple(Path(p).resolve() for p in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
pins = dict(row.split("\t") for row in (here/"PINNED.tsv").read_text().splitlines()[1:])
assert argv[1:] in ([], ["direct"])
for name in ("dirk14-m6-one-two-zero-bw-canceled-clean-reverse-debuts",
             "dirk14-m6-one-two-zero-bw-h2-seven-head-primitive-fit",
             "dirk14-m6-one-two-zero-bw-h2-offgrid-balanced-complement",
             "dirk14-m6-one-two-zero-bw-h2-unheaded-canceled-core"):
    folder = next((r/name for r in roots if (r/name/"SHA256SUMS").is_file() and
                   sha256((r/name/"SHA256SUMS").read_bytes()).hexdigest() == pins[name]))
    actual = check_output(["bash", "replay.sh", *argv[1:]], cwd=folder,
                          env={**environ, "RK_M5_INPUT_ROOTS":pathsep.join(map(str,roots))})
    assert actual == (folder/"replay.txt").read_bytes(), name
    print(f"{name}: exact replay byte-matched")
