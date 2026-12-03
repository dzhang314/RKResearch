"""Both actual full third-adjoint comparisons in the public real control."""
from hashlib import sha256
from math import comb
from os import environ
from pathlib import Path
import sys

R=Path(environ.get("RK_RESEARCH_DIR",Path(__file__).resolve().parent.parent))
P=R/"erk12-f15-three-live-common-z"
pin=(P/"MANIFEST.sha256").read_bytes()
assert sha256(pin).hexdigest()=="9d3ed661bfd5bc30919aa785b324cfe0f045e49b362d2da6ac4fcb28a80b9456"
for line in pin.decode().splitlines():
    h,name=line.split()
    assert sha256((P/name).read_bytes()).hexdigest()==h
sys.path.insert(0,str(P))
from arm import dot,val
from rooted import density,graft,multi,phi_stage,phi_vec
from tableau import build,nz,O,Z,zr

def run(name,gen,calc):
    A,b,g=build()
    D=g[0]; U=g[4]
    clocks=[sum(row,Z) for row in A]
    t=[O-u for u in clocks[15:]]
    N=[row[15:]+[Z]*(4-i) for i,row in enumerate(A[15:])]
    lam=b[15:]
    d3=[sum(lam[j]*t[j]**3*row[i] for j,row in enumerate(N))-lam[i]*t[i]**4/4
        for i in range(4)]
    zr(d3[-1])
    ep=dot(b,[a**12 for a in clocks])-O/13
    zr(ep-U["eps"][0])
    nz(ep)
    f=calc(A)
    def err(t):
        return dot(b,f(t))-O/density(t)
    def marks(t,j):
        return sum((-1)**k*comb(j,k)*err(t+((),)*k) for k in range(j+1))
    count=0
    for n,B in enumerate(gen(8)):
        if n==0:continue
        for u in B:
            values=f(u)
            p=[dot(row,values[:15]) for row in D]
            w=[values[15+i]-val(p,c) for i,c in enumerate(clocks[15:])]
            zr(marks((u,),3)-marks(u,4)/4-dot(d3,w)+13*ep*p[8]/36)
            count+=1
    assert count==200
    other=nz(dot(d3[:3],U["v"])+13*ep/36)
    print(name,"200 real original third marked comparisons; separate signed gate",other.str(19))

if __name__=="__main__":
    run("graft",graft,phi_stage)
    run("multisets",multi,phi_vec)
