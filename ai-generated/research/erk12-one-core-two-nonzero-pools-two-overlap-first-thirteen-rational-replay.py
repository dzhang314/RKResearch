"""Actual raw10 KA and commutator rows in the two-overlap rational corner."""
from hashlib import sha256
from pathlib import Path
import sys

from sympy import Poly

prior=Path(sys.argv[1])
source=prior.read_bytes()
assert sha256(source).hexdigest()=="6d2586581d283ab3b3bd25295f727d21e224010d71893b9aa25fb9bebfd79f39"
sys.argv=[str(prior),*sys.argv[2:]]
base={"__name__":"__main__","__file__":str(prior)}
exec(compile(source,str(prior),"exec"),base)

d3=base["bank"]
old=d3["old"]
p,X,hull,solve=old["p"],old["X"],old["hull"],old["solve"]
one=hull(())
assert p==283

def unit_inverse(f,W):
    if f.gcd(W).degree()!=0:
        raise ValueError("quotient unit")
    return f.invert(W)

def padded(F,G,m,n):
    assert F.degree()<=m and G.degree()<=n
    rows=[]
    for f,degree,width in ((F,m,n),(G,n,m)):
        row=[int(f.nth(j)) for j in range(degree,-1,-1)]
        rows.extend([0]*i+row+[0]*(width-1-i) for i in range(width))
    return solve(rows,[0]*(m+n))[1]

def raw10(rr,index,usual):
    a,c,d,u,t=rr
    T,q,r1,dp,_=old["moments"](*rr)
    gg,ps,qq=d3["atom"](rr,tuple(j for j in range(5) if j!=index))
    assert qq==q
    ya=hull((a,))
    N,Pm=gg.exquo(ya),ps.exquo(ya)
    R1=r1*hull((q,))
    if usual:
        (w1,w0),_,_=old["two_off"](*rr)
        W=Poly(X**2+w1*X+w0,X,modulus=p)
    else:
        W=hull((0,q))
    nr,pm=N.rem(W),Pm.rem(W)
    yn=(hull((0,))*nr).rem(W)
    (r,nu),_=solve([[nr.nth(j),pm.nth(j)] for j in (0,1)],
                   [yn.nth(j) for j in (0,1)])
    nr_inv=unit_inverse(nr,W)
    L4=sum((-int(N.eval(j))*T(j)*old["inv"](dp(j))*hull(i for i in rr if i!=j)
            for j in rr),0*one)
    Q=(-L4*nr_inv).rem(W)
    yr=hull((r,))
    A=(yr*L4+nu*Pm*Q).exquo(W)
    E=(yr*N-nu*Pm).exquo(W)
    if not usual:
        return padded(A,E,3,2)
    cd=hull((c,d))
    ell=(cd*unit_inverse(R1,W)).rem(W)
    factor=(cd*R1*nr_inv).rem(W)
    assert factor.degree()<=0
    lam=int(factor.nth(0))
    theta=(1-a*old["inv"](2*t))%p
    B=(c+d)*one-2*hull((0,))-theta*ell
    F=yr*ya*(cd*R1-lam*N).exquo(W)-(B-lam*ya)*E
    return padded(A,F,3,3)

roles=[(rr,j) for rr in old["roles"] for j in range(1,5)]
assert old["receipt"]("both totals d2 first-thirteen actual raw10",[
    (roles,lambda rr,j:raw10(rr,j,True)),
    (roles,lambda rr,j:raw10(rr,j,False)),
])==[(120,31,5),(120,118,3)]
