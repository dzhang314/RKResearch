"""Bind the immutable literal bad-x old-bank source, not a fitted model."""
from hashlib import sha256
from pathlib import Path
from os import environ
import sys

here=Path(__file__).resolve().parent
root=Path(environ.get("RK_RESEARCH_DIR","/tmp/rk-moving/ai-generated/research"))
name="erk12-f12-bad-x-relaxed-nineteen-ten"
prior=here.parent/name
if not prior.is_dir():prior=root/name
m=(prior/"MANIFEST.sha256").read_bytes()
assert sha256(m).hexdigest()=="dbcacae738de9ae3f3d59978596cb17615e09705469800eca001af7c3bb841fe"
for line in m.decode().splitlines():
    h,n=line.split()
    assert sha256((prior/n).read_bytes()).hexdigest()==h
sys.path.insert(0,str(prior))
