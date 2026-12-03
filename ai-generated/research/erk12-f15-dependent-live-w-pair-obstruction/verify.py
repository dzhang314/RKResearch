"""Literal size-twelve paired comparisons at the exact off-old or contact control."""
from hashlib import sha256
from math import comb
from os import environ
from pathlib import Path
import sys

R0=Path(environ.get("RK_RESEARCH_DIR",Path(__file__).resolve().parent.parent))
CH=(len(sys.argv)>1 and sys.argv[1]=="contact")
d="erk12-f15-contact-dependent-nineteen-eleven" if CH else "erk12-f15-dependent-offold-nineteen-eleven"
sig="804496f2f193ea01f3321e2dfe5c968cd3746a69565d5faba08c8c325ffe379b" if CH else "94bb4cde645f1963f7e5686c67c587f1bc2d05df9377ce635b6b70499a782fdf"
P=R0/d
if not P.is_dir():P=Path(__file__).resolve().parent.parent/d
raw=(P/"MANIFEST.sha256").read_bytes()
assert sha256(raw).hexdigest()==sig
for line in raw.decode().splitlines():
    h,n=line.split()
    assert sha256((P/n).read_bytes()).hexdigest()==h
sys.path.insert(0,str(P))
if CH:
    from reduced import P as CON,add,dot,card,I,mul,nodal,prim,val
else:
    from off import P as CON,add,dot,card,I,mul,nodal,prim,val
from physical import build,nz,O,Z,zr
sys.path.insert(0,str(CON))
from rooted import density,graft,multi,phi_stage,phi_vec

def run(name,calc):
    A,b,r=build()
    D,_,old,raw,lam,N,ds,G=r
    a,b0,w,_=raw
    h,e,z=old[-4:-1]
    AA=O-a;BB=O-b0;SS=O-w
    sig=-BB**2/(AA*(3*BB-2*AA))
    P=mul(G["K5"],nodal([h,e]))
    K=G["K9"]
    pstar=nodal(old[:-1])
    Gstar=add(prim(pstar,O),[-q/9 for q in K])[:-1]
    U=[lam[0]*AA*val(P,a),lam[1]*BB*val(P,b0),(b[14]+b[17])*SS*val(P,w),b[13]*(O-z)*val(P,z)]
    ca=AA*(3*BB-2*AA)/(2*BB*SS*(a-b0)*(a-w))
    cb=BB/(2*SS*(b0-a)*(b0-w))
    q2=ca+cb
    nu=N[2][:2]
    def J3(t):return AA*BB*t/2-(AA+BB)*t**2/3+t**3/4
    def Jnu(t):
        R=ca*BB+cb*AA
        return SS*R*t/2-(R+SS*q2)*t**2/3+q2*t**3/4
    Ea=J3(AA)+AA*(AA-BB)*(a-w)/4
    l1=AA*(3*BB-2*AA)*(a-w)/(2*BB*SS)
    M0=SS*BB*(AA-BB)/(2*(3*BB-2*AA))*q2-G["tau"]
    Ma=Jnu(AA)+M0*l1
    R=U[0]*(a-z)-sig*U[1]*(b0-z)
    V=nz(U[2]*(w-z))
    zr(Ea*R+J3(SS)*V)
    delta=nz(AA*(AA-SS)**2*(BB-SS)/8)
    zr(Ea*Jnu(SS)-Ma*J3(SS)-delta)
    f=calc(A)
    def err(t):return dot(b,f(t))-O/density(t)
    def mark(t,j):return sum((-1)**k*comb(j,k)*err(t+((),)*k)for k in range(j+1))
    def decode(t):
        u=f(t)
        p=[dot(r0,u[:15])for r0 in D]
        return [u[15+i]-val(p,c)for i,c in enumerate(raw)]
    safe8=((),)*7
    pf=decode((safe8,))
    pair=nz(dot(nu,pf[:2]))
    nf=(lam[2]*(G.get("gamma",a)-w)*(-pair))
    Rmix=nz(Ma*R+Jnu(SS)*V)
    zr(Rmix-nf)
    nz(Ea)
    zr(Ea*Rmix-delta*V)
    vv=decode(((safe8,),))
    test=nz(mark((((safe8,),),),1)-mark(((safe8,),),2)/2)
    zr(vv[2]-pair)
    zr(test-ds[1][2]*pair)
    # Direct integrated actual old derivative combination, independent of
    # the weighted residues and of the older paired-recursion residual.
    ACT=sum(nu[i]*I(mul(card(raw,i),Gstar),O,O)/lam[i] for i in range(2))
    Q=dot(nu,[val(K,a),val(K,b0)])
    zr(Rmix-lam[2]*(ACT+(O/9-G["tau"])*Q))
    print(name,"original mixed scalar obstruction",Rmix.str(19),"live w",V.str(19),"det",delta.str(19))
    print("literal next paired / separated size12 first covariance",pair.str(19),test.str(19))

if __name__=="__main__":
    run("graft",phi_stage)
    run("multisets",phi_vec)
