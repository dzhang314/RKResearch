#!/usr/bin/env python3
"""Exact residue fields of the last origin-in, two-contrast rank-zero packet."""
from hashlib import sha256
from math import gcd
from pathlib import Path
from runpy import run_path
from flint import fmpq as F, fmpq_poly as P, fmpz_mod_poly_ctx as C

base = Path(__file__).resolve().parent.parent / 'erk16-paid-reflected-rank-one-full-band'
data=run_path(str(base/'replay.py'))
E, xx, pmul, prim, strip, markers = (
    data[k] for k in ('E','xx','pmul','prim','strip','markers')
)

def two_norms(a):
    Q=[E(1)]
    for j in markers:
        if j!=a:
            Q=pmul(Q,[-xx[j],E(1)])
    R=prim(pmul(Q,[0,1]),a)
    Fw=pmul(Q,[-1,1])
    U=prim(Fw,4)-prim(Fw,a)
    out=tuple(v.norm() for v in (R,U))
    assert out==(R.matrix_norm(),U.matrix_norm())
    assert all(strip(q.denom())==1 for q in out)
    return out

z=P([0,1])
D=(2*z-1)*P([1,-33,319,-1287,2431,-2145,715])/1430
Qcoeff=[sum((D[j]*z**(j-k-1) for j in range(k+1,8)),P()) for k in range(7)]

def primitives(mask):
    coeff=[P() for _ in range(len(Qcoeff)+len(mask)-1)]
    for i,a in enumerate(Qcoeff):
        for j,b in enumerate(mask):
            coeff[i+j]=coeff[i+j]+a*b
    return (sum((a*z**(i+1)/(i+1) for i,a in enumerate(coeff)),P()),
            sum((a/(i+1) for i,a in enumerate(coeff)),P()))

def run():
    info=((0,5053,48,(31,163)),(1,21498727,16,(17,953,1327)))
    for a,value,power,primes in info:
        R,U=two_norms(a)
        assert gcd(strip(R.numer()),strip(U.numer()))==value**power
        prod=1
        for p in primes:
            prod*=p
        assert prod==value
        print('orbit',a,'paid-stripped gcd',value,'^',power,'=',primes,'to that power',
              'exact norm pair sha256',sha256((str(R)+'|'+str(U)).encode()).hexdigest())
    rev,_=primitives([0,1])
    left,right=primitives([-1,1])
    fwd=right-left
    H=z*(z-1)*D
    W=P([sum((H[j]/(j-k) for j in range(k+1,10)),F(0)) for k in range(9)])
    assert W(0)/H.derivative()(0)==W(1)/H.derivative()(1)==F(1,72)
    print('rational endpoint weights',F(1,72),F(1,72))
    for p,want,irr in (
        (17,[2,16,1],True),(31,[15,1],False),(163,[81,1],False),
        (953,[138,952,1],True),(1327,[307,1326,1],False)
    ):
        ctx=C(p)
        def reduce(poly):
            return ctx([int(a.numer())*pow(int(a.denom()),-1,p)%p for a in poly])
        g=reduce(D).gcd(reduce(rev)).gcd(reduce(fwd))
        assert g==ctx(want)
        assert all(e==1 for _,e in g.factor()[1])
        if len(want)==3:
            assert (len(g.factor()[1])==1)==irr
        if p==1327:
            assert g==ctx([-659,1])*ctx([-669,1])
        print(p,'joint geometric polynomial',g,'factors',g.factor()[1])

if __name__=='__main__':
    run()
