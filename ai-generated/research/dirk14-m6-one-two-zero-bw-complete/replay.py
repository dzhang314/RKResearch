#!/usr/bin/env python3
"""Pin the original scope and run both compensated prefix arithmetic gates."""
from hashlib import sha256
from os import environ, pathsep
from pathlib import Path
from subprocess import run
from sys import argv

assert argv[1:] in ([], ["direct"])
here = Path(__file__).resolve().parent
roots = tuple(Path(p).resolve() for p in environ.get(
    "RK_M5_INPUT_ROOTS", str(here.parent)).split(pathsep))
rows = (here / "PINNED.tsv").read_text().splitlines()
assert rows[0] == "packet\tmanifest_sha256"
folders = {}
for row in rows[1:]:
    packet, expected = row.split("\t")
    assert Path(packet).name == packet and len(expected) == 64
    folder = next((r / packet for r in roots
                   if (r / packet / "SHA256SUMS").is_file()
                   and sha256((r / packet / "SHA256SUMS").read_bytes()).hexdigest() == expected), None)
    assert folder is not None, (packet, expected)
    lines = (folder / "SHA256SUMS").read_text().splitlines()
    assert lines and packet not in folders
    for line in lines:
        digest, path = line.split(maxsplit=1)
        assert sha256((folder / path.removeprefix("*")).read_bytes()).hexdigest() == digest, (packet, path)
    folders[packet] = folder
    print(packet, len(lines), flush=True)
print(f"Verified {len(folders)} direct mathematical endpoint manifests and all entries.", flush=True)
for child in ("dirk-two-indicator-mask-one-fifth-direction-obstruction",
              "dirk-one-indicator-one-local-mask-fifth-rank-obstruction"):
    run(["bash", str(folders[child] / "replay.sh"), *argv[1:]], check=True,
        env=dict(environ, RK_M5_INPUT_ROOTS=pathsep.join(map(str, roots))))
print("Original real M6 (1,2): zero numerical ordinary head pools excluded.")
