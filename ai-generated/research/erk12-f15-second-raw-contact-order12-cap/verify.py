"""Original b and w paid/missed scalar quantities in the verified b-old control."""
from hashlib import sha256
from os import environ
from pathlib import Path
import sys
R=Path(environ.get("RK_RESEARCH_DIR",Path(__file__).resolve().parent.parent))
P=R/"erk12-f15-second-raw-contact-nineteen-eleven"
if not P.is_dir():P=Path(__file__).resolve().parent.parent/P.name
pin=(P/"MANIFEST.sha256").read_bytes()
assert sha256(pin).hexdigest()=="c0ffa9c0cb82e5e4844966dd093a68853fc48a51e5f6e51471ecd6cd4be050d8"
for line in pin.decode().splitlines():
    h,n=line.split()
    assert sha256((P/n).read_bytes()).hexdigest()==h
sys.path.insert(0,str(P))
from second import P as CON,add,dot,I,nodal,prim,scale,mul,val
from physical import build,nz,zr,O,Z
sys.path.insert(0,str(CON))
from rooted import phi_stage,phi_vec,multi,graft,size

def run(name,gen,calc):
    A,b,g=build()
    D,Q,old,raw,lam,N,ds,U=g
    a,b0,w,_=raw; h,e,z=old[-4:-1]
    AA=O-a;BB=O-b0;SS=O-w
    Pi=mul(U["K5"],nodal([h,e]))
    Pstar=mul(Pi,[-z,O])
    K=U["K9"]
    Gstar=add(prim(Pstar,O),scale(K,-O/9))[:-1]
    V=(w-z)*(b[14]+b[17])*SS*val(Pi,w)
    Y=(a-z)*lam[0]*AA*val(Pi,a)
    J=lambda t,C:AA*C*t/2-(AA+C)*t*t/3+t**3/4
    Db=BB*(b0-a)*(b0-w)
    Dw=SS*(w-a)*(w-b0)
    mb=N[1][0]*lam[1]/lam[0]
    mw=N[2][0]*lam[2]/lam[0]
    ua=lam[0]*U["v"][0]
    qb=I(mul(mul([O,-O],nodal([a,w])),Gstar),O,O)-Db*mb*ua
    qw=I(mul(mul([O,-O],nodal([a,b0])),Gstar),O,O)-Dw*mw*ua
    zr(qb-J(AA,SS)*(Y-AA*ua)-J(SS,SS)*V)
    zr(qw-J(AA,BB)*(Y-AA*ua)-J(SS,BB)*V)
    dt=nz(-AA*AA*SS*(AA-SS)**2*(BB-SS)/24)
    zr(J(AA,SS)*qw-J(AA,BB)*qb-dt*V)
    nz(V)
    f=calc(A)
    def fd(t):
        y=f(t)
        p=[dot(q,y[:15])for q in D]
        return p,[y[15+i]-val(p,c)for i,c in enumerate(raw)]
    count=0
    for t in gen(7)[7]:
        if all(size(s)<=5 for s in t):continue
        p,v=fd(t)
        p8=nz(p[8])
        zr(v[0]+p8*U["v"][0])
        for x in fd((t,))[1][1:3]:zr(x)
        count+=1
    assert count==20
    safe8=((),)*7
    actual=nz(fd((safe8,))[1][1])
    zr(qb+Db*lam[1]*(U["mark"]-w)*actual)
    print(name,"20 true mixed b/w unaries, actual next b residual",actual.str(19))
    print("original uneliminated b,w no-tap residuals and live pooled pivot",qb.str(19),qw.str(19),V.str(19))

if __name__=="__main__":
    run("graft",graft,phi_stage)
    run("multisets",multi,phi_vec)
