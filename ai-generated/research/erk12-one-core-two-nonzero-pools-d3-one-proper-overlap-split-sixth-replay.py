"""Three raw doubles, sole proper overlap at a: a measured split sixth."""
from hashlib import sha256
from math import prod
from pathlib import Path
import sys

prior=Path(sys.argv[1])
source=prior.read_bytes()
assert sha256(source).hexdigest()=="c801e994a1bfda4847c6b78c4df16c583c367e77001855898821efaa7331e44c"
sys.argv=[str(prior),*sys.argv[2:]]
old={"__name__":"__main__","__file__":str(prior)}
exec(compile(source,str(prior),"exec"),old)

p=old["p"]
assert p==283

def split_six(rr,order):
    a,c,d,u,t=rr
    if order:
        c,d=d,c
    q,y=1-c,1-d
    (B,C),_,_=old["two_off"](*rr)
    Quad=old["bank"]["quad"](B,C)
    x=Quad(1,-1)
    W=lambda z:z*prod(z-(1-j) for j in (c,d,u,t))
    wp=W(2*q)
    if not wp%p:
        raise ValueError("early critical marker must be a unit")
    assert W(q)==W(y)==0
    return old["bank"]["early"]((q,x,y),(0,1,2),w=(wp,0,W(x),0))

roles=[(rr,j) for rr in old["roles"] for j in (0,1)]
assert old["receipt"]("one proper overlap a, d3 split sixth",[
    (roles,split_six),
])==[(60,26,0)]
