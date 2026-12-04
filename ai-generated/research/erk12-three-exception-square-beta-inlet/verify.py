"""Actual unscaled shifted output and exact scalar quotient alignment."""
from new_high import *
from functools import lru_cache
from math import prod
assert abs(arb_mat([F0_new(v.T[j][1])+[O if v.T[j][0]==6 else Z] for j in HI]).det())>arb("1e-11")
A15,q4,r3b,r2b,H,lam,th2,A,p6,rd=make(v.rational(1,200),v.rational(3,5))
z0=v.rational(7,10)
q3,_=add_calc(A15,3,z0,r3b,q4,H)
A16=act(A15,q3,q4,z0)
# This construction does not yet provide a full second-Beta companion on 15.
assert abs(rd[179])>arb('1e-6')
# All second Beta nonunaries (through size eight) are exact; the separated
# failure above is the actual unary over a genuine nonunary size-seven child.
for i,q in rd.items():
    if i<85 or len(v.T[i][1])!=1:ck(q)
@lru_cache(None)
def size(t):return 1+sum(size(u)for u in t)
@lru_cache(None)
def density(t):return size(t)*prod(density(u)for u in t)
def graft(t):
    yield tuple(sorted(t+((),)))
    for i,u in enumerate(t):
        for w in graft(u):yield tuple(sorted(t[:i]+(w,)+t[i+1:]))
def run_rows(M,rows,depth):
    @lru_cache(None)
    def F(t):
        cs=[F(u)for u in t]
        return [prod((v.ev(row,col[:i])for col in cs),start=O)for i,row in enumerate(M)]
    layer={()};total=0
    for n in range(1,depth+1):
        for t in layer:
            for q,ell in rows:ck(v.ev(q,F(t))-ell(n-1)*n/density(t))
        total+=len(layer)
        if n<depth:layer={w for t in layer for w in graft(t)}
    return total
raw=run_rows(B10,[(W,weighted)],7)
n15=run_rows(A15,[(q4,lambda d:v.beta(d,4)),(r3b,lambda d:v.beta(d,3))],8)
n16=run_rows(A16,[(q3,lambda d:v.beta(d,3))],9)
assert (raw,n15,n16)==(85,200,486)
print('unscaled rooted replays: original weighted base',raw,'two Beta rows at width15',n15,
      'third Beta at nonunit width16',n16)
print('outstanding Beta2 width15 unary defect (normalized)',rd[179].str(15))
