#!/usr/bin/env python3
"""Verify exact public input blobs and the private original-rank ingress."""
import argparse, hashlib, subprocess
from pathlib import Path

p=argparse.ArgumentParser()
p.add_argument("--repo",required=True)
a=p.parse_args()
here=Path(__file__).resolve().parent
rows=(here/"PINNED.tsv").read_text().splitlines()
commit=rows[0].split("\t")[1]
for r in rows[1:]:
    path,digest=r.split("\t")
    if path.startswith("../"):
        s=(here/path).read_bytes()
    else:
        s=subprocess.check_output(["git","-C",a.repo,"show",commit+":"+path])
    assert hashlib.sha256(s).hexdigest()==digest,path
    print(path,"OK")

