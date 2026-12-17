"""Complete sole-origin d3 split via the genuine scalar supported fifth."""
from functools import cache
from hashlib import sha256
from pathlib import Path
import sys

from sympy import Poly, symbols

prior=Path(sys.argv[1])
source=prior.read_bytes()
assert sha256(source).hexdigest()=="cf5ff0f08d6fa9afd517f3d03e68e459664a07ca7bdce37b4774c160fea0536f"
sys.argv=[str(prior),*sys.argv[2:]]
base={"__name__":"__main__","__file__":str(prior)}
exec(compile(source,str(prior),"exec"),base)

B=base["G"]
O=B["old"]
p,X,I,hull=O["p"],O["X"],O["inv"],O["hull"]
assert p==283
b=symbols("b")
@cache
def p0(rr):
    a,c,d,u,t=rr
    T,q,r,dp,C=O["moments"](*rr)
    Cu,Ct=C(u),C(t)
    (Za,Zc,Zd),_=O["solve"]([[1,1,1],[a,c,d],[T(a),T(c),T(d)]],
                             [Cu+Ct,u*Cu+t*Ct,T(u)*Cu+T(t)*Ct])
    mm=O["bank"]["M"]
    def weight(y):
        z=2*y-1
        leg=(231*z**6-315*z**4+105*z*z-5)%p
        if not leg:raise ValueError("proper ordinary weight")
        return y*I(leg*leg)%p
    P=hull(())*0
    for y,Z in zip(rr,(Za,Zc,Zd,-Cu,-Ct)):
        v=Z*I(1-y)*I(weight(y))*I(mm(a,y))*I(dp(y))%p
        P+=v*hull(1-k for k in rr if k!=y)
    return P

def late(rr,j):
    if j==0:
        (g,h),_,_=O["two_off"](*rr)
        return Poly(X**2+g*X+h,X,modulus=p)
    Q=B["gate"](rr)[0]
    return Q*I(Q.nth(2))

def mate3(rr,j):
    P=p0(rr)
    Q=late(rr,j)
    return int(Q.resultant(P.compose(Poly(2-2*X,X,modulus=p)).rem(Q)))%p

@cache
def earlyquadratic_norm(rr):
    P=p0(rr)
    P*=I(P.nth(4))
    _,p1,p2,p3,p4=[P.nth(i) for i in range(5)]
    z=1-X
    A=p2+p3*(z+3*I(2)*b)+p4*(z*z+3*I(2)*b*z+7*I(4)*b*b)
    C=p1+3*I(2)*b*p2+7*I(4)*b*b*p3+15*I(8)*b*b*b*p4
    E=b**3*A+8*C*(z*z-I(2)*b*z-I(4)*b*b)
    proj=Poly(P.as_expr().subs(X,b),b,X,modulus=p).resultant(Poly(E,b,X,modulus=p))
    return proj

def mate67(rr,j):
    Q=late(rr,j)
    E=earlyquadratic_norm(rr)
    return int(Q.resultant(E.rem(Q)))%p
roles=[(rr,j) for rr in O["roles"] for j in (0,1)]
assert O["receipt"]("sole-origin actual early split 3 or 6/7",[
    (roles[::2],mate3),(roles[1::2],mate3),
    (roles[::2],mate67),(roles[1::2],mate67),
])==[(30,116,0),(30,261,1),(30,95,0),(30,128,2)]
