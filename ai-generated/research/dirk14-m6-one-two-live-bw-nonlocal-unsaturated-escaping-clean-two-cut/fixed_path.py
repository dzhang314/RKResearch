#!/usr/bin/env python3
from hashlib import sha256
from os import environ, pathsep
from pathlib import Path
from sys import argv
here=Path(__file__).resolve().parent
key,entry=argv[1:]
row=next(x for x in (here/"PINNED.tsv").read_text().splitlines()[1:] if x.split("\t")[0]==key)
digest=row.split("\t")[1]
for root in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep):
    path=Path(root).resolve()/key
    manifest=path/"SHA256SUMS"
    if manifest.is_file() and sha256(manifest.read_bytes()).hexdigest()==digest:
        print(path/entry)
        break
else:
    assert False,(key,digest)
