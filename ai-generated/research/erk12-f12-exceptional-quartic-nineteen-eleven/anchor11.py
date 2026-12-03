"""Bind the exact independently frozen high-ready twelve-row head."""
from hashlib import sha256
from os import environ
from pathlib import Path
import sys
directory="erk12-f12-exceptional-quartic-nineteen-ten"
root=Path(environ.get("RK_RESEARCH_DIR","/tmp/rk-moving/ai-generated/research"))
src=root/directory
if not src.is_dir():src=Path(__file__).resolve().parent.parent/directory
raw=(src/"MANIFEST.sha256").read_bytes()
assert sha256(raw).hexdigest()=="46868c553c1165815685c19a366342aa13afebc0c46603987b85b75a8d83d103"
for line in raw.decode().splitlines():
    h,n=line.split()
    assert sha256((src/n).read_bytes()).hexdigest()==h
sys.path.append(str(src))
