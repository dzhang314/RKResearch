"""Sole-origin double, d3 first proper13: the remaining fixed late-profile checks."""
from hashlib import sha256
from pathlib import Path
import sys

from sympy import Poly

rational,common=map(Path,sys.argv[1:3])
rbytes,cbytes=rational.read_bytes(),common.read_bytes()
assert sha256(rbytes).hexdigest()=="d0838f103bd385190dfc0622ed416ebfda7bf39bec1797652852c84083c34c6f"
assert sha256(cbytes).hexdigest()=="aa71ca1d8bd6976227cfc15097d1bac832ae6caec825986dc48caaaa9156c520"
sys.argv=[str(common),*sys.argv[3:]]
G={"__name__":"__main__","__file__":str(common)}
exec(compile(cbytes,str(common),"exec"),G)

# Reuse only the pinned rational selector's functions, not a second legacy run.
start=rbytes.index(b"def unit_inverse")
stop=rbytes.index(b"\nroles=",start)
consumer=dict(G)
exec(compile(rbytes[start:stop],str(rational),"exec"),consumer)

O,D=G["old"],G["d3"]
hull,p,X,inv=O["hull"],O["p"],O["X"],O["inv"]
assert p==283

def mixed_late(rr,j):
    a,c,d,u,t=rr
    _,q,r,_,_=O["moments"](*rr)
    (w1,w0),_,_=O["two_off"](*rr)
    W=Poly(X**2+w1*X+w0,X,modulus=p)
    Gamma=G["gate"](rr)[0]
    Gamma*=inv(int(Gamma.nth(2)))
    Pm=hull(rr[k] for k in range(1,5) if k!=j)
    ya,cy=hull((a,)),hull((0,))
    Q0=Poly(X-a*inv(2),X,modulus=p)
    N=D["atom"](rr,(0,1,2))[0].exquo(ya)
    L4=-N*Q0-inv(6)*cy*ya**2*r*hull((q,))
    Q=(-L4*G["unit_inverse"](N.rem(W),W)).rem(W)
    Lr,Vr=L4.rem(Gamma),(Pm*Q).rem(Gamma)
    f,g=[(Pm*Lr.nth(i)+N*Vr.nth(i)).rem(W) for i in (0,1)]
    norm=(f*f-Gamma.nth(1)*f*g+Gamma.nth(0)*g*g).rem(W)
    return int(W.resultant(norm))%p

only=[(rr,0) for rr in O["roles"]]
cubic=[(rr,j) for rr in O["roles"] for j in range(1,5)]
assert O["receipt"]("first13 d3 sole-origin late profiles",[
    (only,lambda rr,j:consumer["raw10"](rr,j,True)),
    (cubic,mixed_late),
    (only,mixed_late),
])==[(30,193,2),(120,241,4),(30,258,1)]
