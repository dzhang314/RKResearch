#!/usr/bin/env python3
"""Verify and cold-replay each exact member of the original escaping-head dispatch."""
from hashlib import sha256
from os import environ,pathsep
from pathlib import Path
from subprocess import run
from sys import argv

assert argv[1:] in ([],["direct"])
here=Path(__file__).resolve().parent
roots=tuple(Path(x).resolve() for x in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
rows=(here/"PINNED.tsv").read_text().splitlines()
assert rows[0]=="packet\tmanifest_sha256"
assert len(rows)==10
env=dict(environ,RK_M5_INPUT_ROOTS=pathsep.join(map(str,roots)))
for row in rows[1:]:
    name,digest=row.split("\t")
    assert Path(name).name==name and len(digest)==64
    folder=next((r/name for r in roots if (r/name/"SHA256SUMS").is_file()
                 and sha256((r/name/"SHA256SUMS").read_bytes()).hexdigest()==digest),None)
    assert folder is not None,(name,digest)
    entries=(folder/"SHA256SUMS").read_text().splitlines()
    assert entries
    for entry in entries:
        h,k=entry.split(maxsplit=1)
        assert sha256((folder/k.removeprefix("*")).read_bytes()).hexdigest()==h,(name,k)
    print(name,digest,flush=True)
    sub=run(["bash",str(folder/"replay.sh"),*argv[1:]],env=env,check=True,stdout=-1)
    assert sub.stdout==(folder/"replay.txt").read_bytes(),name
    print("Exact child replay matched.",flush=True)
print("Original real M6 (1,2) live-pool nonlocal unsaturated escaping fourth excluded.")
