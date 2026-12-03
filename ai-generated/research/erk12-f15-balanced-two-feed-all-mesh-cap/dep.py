"""Pinned exact lower bank and canonical balanced-entrance routines."""
from hashlib import sha256
from pathlib import Path
from os import environ
import sys

P=Path(__file__).resolve().parent
R=Path(environ.get("RK_RESEARCH_DIR",P.parent))
SRC=R/"erk12-f15-balanced-two-feed-entrance"
m=(SRC/"MANIFEST.sha256").read_bytes()
assert sha256(m).hexdigest()=="261f5e44204faa6278047dc4d63056014493207828b6ae980a10f0cf72c6e257"
for line in m.decode().splitlines():
    h,n=line.split()
    assert sha256((SRC/n).read_bytes()).hexdigest()==h
sys.path.insert(0,str(SRC))
from core import read,ar,Z,O,I,val,mul,nodal,dot,zr,nz,rank,extend,update,read_open
from rooted import graft,multi,phi_stage,phi_vec,size,density,key
from ingress import e,intD,det
sys.path.pop(0)
