"""Exact next strict V7 receiver exclusion for the fixed rank-repair fibre."""
from pathlib import Path
import sys
home=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(home/'erk12-off-one-complementary-rank-repair'))
from certify_complement import *
def check_next(S):
    h=[S[k]for k in ('P','J','d','k')]
    P,J,d,k=h
    z,o=I(0),I(1)
    mod=lambda a:(rem(a,J)+[z]*5)[:5]
    M=[[x[i]for x in map(mod,([0]*j+P for j in range(5)))]for i in range(5)]
    inv,piv=solve_rect(M,[o,z,z,z,z],5)
    assert all(I.box(t).sign()for t in piv)
    next0=[]
    for v in range(5):
        w=int0(xy(mod(mul(P,J[v+1:])),-1))
        w[0]=-ev(w,o)
        next0.append(mod(mul(mul(w,inv),[-d,1])))
    candidates=[]
    for i in range(2,5):
        p=[a[i]for a in next0]
        q,s=pdiv(p,[-d,o]);assert all(contains0(t)for t in s)
        assert q[-1].sign()
        candidates.append(q)
    pp=candidates
    rows=[f+[z]*i+[z]*(2-i)for f in [] for i in ()]  # unused
    for i in range(1,3):
      for j in range(i):
        f,g=pp[i],pp[j]
        rows=[[z]*m+f+[z]*(2-m)for m in range(3)]+[[z]*m+g+[z]*(2-m)for m in range(3)]
        try:
            _,pv=solve_rect(rows,[z]*6,6)
        except AssertionError:continue
        val=prod(pv,start=o)
        assert val.sign()
        print("No second strict clock for this fixed complementary ingress. Deflated cubic pair and absolute determinant",
              [j,i], (val if val.sign()>0 else -val).show(),flush=True)
        return
    raise AssertionError("No separated resultant on this anchor")

if __name__=='__main__':
    S=verify()
    check_next(S)
