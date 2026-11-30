"""Exact guard-separated Jacobi minors for the movable off-one low anchor."""
from starter import *
from math import comb

def check(P):
    e,x,y,d,*_=P
    W=nod([ZERO,e,x,y,d])
    for k in (1,2):
        def moment(j):
            return sum(a*sum(C(Q((-1)**m*comb(k,m),i+m+j+1))for m in range(k+1))
                  for i,a in enumerate(W))
        h=[moment(j)for j in range(4)]
        D0=h[0]*h[2]-h[1]*h[1]
        D1=h[0]*h[3]-h[1]*h[2]
        assert any(sign(v)for v in [D0,D1])
        print('Exact bounded shifted Jacobi elimination k=',k,'2 minors',str(D0),str(D1),flush=True)
if __name__=='__main__':check(poles())
