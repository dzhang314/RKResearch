"""True first-adjoint mark identities independently of any rho assumption."""
from hashlib import sha256
from math import comb
from os import environ
from pathlib import Path
import sys
P=Path(environ.get("RK_RESEARCH_DIR",Path(__file__).resolve().parent.parent))/"erk12-f15-three-live-common-z"
pin=(P/"MANIFEST.sha256").read_bytes()
assert sha256(pin).hexdigest()=="9d3ed661bfd5bc30919aa785b324cfe0f045e49b362d2da6ac4fcb28a80b9456"
for line in pin.decode().splitlines():
    h,n=line.split()
    assert sha256((P/n).read_bytes()).hexdigest()==h
sys.path.insert(0,str(P))
from tableau import build,O,Z,nz,zr
from arm import dot,val
from rooted import density,graft,multi,phi_stage,phi_vec

def run(nm,gen,calc):
    A,b,g=build()
    D,_,_,_,G,_,raw,_,_,_,_,d=g
    f=calc(A)
    eta=d[1][:3]
    assert all(0 not in q for q in eta)
    K=G["K9"]; k=[val(K,s) for s in raw[:3]]
    def CM(u,j=1):return [c**j*v for c,v in zip(raw[:3],u,strict=True)]
    eCK=nz(dot(eta,CM(k)))
    zr(dot(eta,k))
    zr(eCK-(raw[0]-raw[1])*eta[0]*k[0])
    def pd(t):
        y=f(t);p=[dot(q,y[:15])for q in D]
        return p,[y[15+i]-val(p,c)for i,c in enumerate(raw[:3])]
    def err(t):return dot(b,f(t))-O/density(t)
    def mf(t,j):return sum((-1)**i*comb(j,i)*err(t+((),)*i)for i in range(j+1))
    B=gen(8);n=0
    for t in (u for arr in B[:8] for u in arr):
        p,q=pd(t)
        l8=p[8]; l7=p[7]
        true=[dot(eta,pd(t+((),)*i)[1])for i in (1,2,3)]
        direct=[dot(eta,CM(q)),
                dot(eta,CM(q,2))+l8*eCK,
                dot(eta,CM(q,3))+l8*dot(eta,CM(k,2))+(l7-K[8]*l8)*eCK]
        for i,(v,w) in enumerate(zip(true,direct,strict=True),1):
            zr(v-w)
            S=t+((),)*i
            zr(mf((S,),1)-mf(S,2)/2-v)
        n+=1
    assert n==85
    # An actual marked chain input exhibits a separate original obstruction.
    t=()
    for _ in range(6):t=(t,)
    lo,_=pd(t);nz(lo[8])
    print(nm,"85 true inputs, 255 original added-leaf comparisons; eta C K",eCK.str(19))
if __name__=="__main__":
    run("graft",graft,phi_stage)
    run("multisets",multi,phi_vec)
