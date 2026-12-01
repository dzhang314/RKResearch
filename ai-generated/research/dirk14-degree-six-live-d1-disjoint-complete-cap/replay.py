"""Outward specialization of the coprime old kernel, independently of new clocks."""
from pathlib import Path
import sys

base=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(base/"dirk14-degree-six-reversible-quadratic-old-root"))
from root import Q,out


def remainder(a,b):
    a=list(a)
    assert abs(b[-1])>Q("1e-4")
    while len(a)>=len(b):
        k=len(a)-len(b)
        u=a[-1]/b[-1]
        for j in range(len(b)-1):
            a[k+j]-=u*b[j]
        a.pop()  # exact leading cancellation
    return a


assert -Q("1.47e-6")<out["e2"]<-Q("1.45e-6")
p,q=out["p"][:-1],out["q"]  # actual free coefficient pairs (1,0) and (0,1)
for degree in (4,3,2,1,0):
    q,p=p,remainder(q,p)
    assert len(p)==degree+1 and abs(p[-1])>Q("1e-4")
print("Both actual old-kernel polynomials are coprime: live Euclidean remainder degrees 4,3,2,1,0 on the exact real box.")
