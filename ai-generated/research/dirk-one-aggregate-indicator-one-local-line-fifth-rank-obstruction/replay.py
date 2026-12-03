#!/usr/bin/env python3
from hashlib import sha256
from os import environ,pathsep
from pathlib import Path
from subprocess import run
from sys import argv
assert argv[1:] in ([],["direct"])
here=Path(__file__).resolve().parent
roots=tuple(Path(p).resolve() for p in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
pins=(here/"PINNED.tsv").read_text().splitlines()
assert pins[0]=="packet\tmanifest_sha256"
paths={}
for row in pins[1:]:
    name,digest=row.split("\t")
    assert Path(name).name==name and len(digest)==64
    p=next((root/name for root in roots if (root/name/"SHA256SUMS").is_file()
            and sha256((root/name/"SHA256SUMS").read_bytes()).hexdigest()==digest), None)
    assert p is not None,(name,digest)
    lines=(p/"SHA256SUMS").read_text().splitlines()
    assert lines
    for line in lines:
        h,f=line.split(maxsplit=1)
        assert sha256((p/f.removeprefix("*")).read_bytes()).hexdigest()==h
    paths[name]=p
    print(name,len(lines),flush=True)
child=paths["dirk-one-indicator-one-local-mask-fifth-rank-obstruction"]
r=run(["bash",str(child/"replay.sh"),*argv[1:]],env=dict(environ,RK_M5_INPUT_ROOTS=pathsep.join(map(str,roots))),check=True,stdout=-1)
assert r.stdout==(child/"replay.txt").read_bytes()
print("Actual principal-prefix indicator determinant replay matched.")
r=run(["python3","-B",str(here/"aggregate.py"),*argv[1:]],check=True,stdout=-1)
print(r.stdout.decode().strip())
