"""Both numerical measures nonzero, all three raw doubles overlap, first proper13."""
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import sys

from sympy import Poly

prior=Path(sys.argv[1])
source=prior.read_bytes()
assert sha256(source).hexdigest()=="c801e994a1bfda4847c6b78c4df16c583c367e77001855898821efaa7331e44c"
sys.argv=[str(prior),*sys.argv[2:]]
old={"__name__":"__main__","__file__":str(prior)}
exec(compile(source,str(prior),"exec"),old)

p,X=old["p"],old["X"]
hull,inv=old["hull"],old["inv"]
M=old["bank"]["M"]
assert p==283

def atom(rr,inds):
    a,c,d,u,t=rr
    _,q,r,_,_=old["moments"](*rr)
    Pi=hull((c,d,u,t))
    R1=r*(X-q)
    Mover=X*(6*X**2-15*a*X+10*a*a)*inv(120)
    G=(-4*Poly(R1*Mover,X,modulus=p)
       +4*r*(a-q)*M(a,a)*inv(120*a*int(Pi.eval(a)))*Pi)
    labels=(1,c,d,u,t)  # Possible missing preterminal labels; a always overlaps.
    P=hull((a,*(labels[i] for i in inds)))
    return G,P,q

def rank_pair(rr,inds):
    G,P,_=atom(rr,inds)
    (B,C),_,_=old["two_off"](*rr)
    W=Poly(X**2+B*X+C,X,modulus=p)
    assert W.eval(1)%p
    a,b=G.rem(W),P.rem(W)
    return int(a.nth(1)*b.nth(0)-a.nth(0)*b.nth(1))%p

def true_pole(rr,inds):
    G,P,q=atom(rr,inds)
    return int(G.eval(0)*P.eval(q)-G.eval(q)*P.eval(0))%p

roles=[(rr,j) for rr in old["roles"] for j in combinations(range(5),3)]
assert old["receipt"]("both totals d3 first-thirteen actual K",[
    (roles,rank_pair),
    (roles,true_pole),
])==[(300,202,10),(300,17,1)]
