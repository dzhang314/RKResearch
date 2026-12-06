#!/usr/bin/env python3
"""Independent MPFR cross-check of eight selected exact binary RNE calibrations."""
from pathlib import Path
import sys,json,argparse
import gmpy2 as G
p=argparse.ArgumentParser();p.add_argument('--source',type=Path,required=True);o=p.parse_args()
sys.path.insert(0,str(o.source.resolve()/'erk-accuracy-analytic-nonpolynomial-holdout'))
import analytic_run as AR
Q=G.mpq
class P:
    def __init__(self,d,n):self.d=d;self.n=n
    def guard(self,y):return True
    def evaluator(self,F):
        return lambda t,y:(F(1),y[0],y[0]*y[1]) if self.n else (F(1),)+y[:-1]
data=json.loads((Path(__file__).resolve().parent/'expected.json').read_text())['receipts']
for c in data:
    m=2**c['k'];q=c['q']
    A=((),(Q(1,2),),(Q(6,m),Q(1,2)-Q(6,m)),(0,Q(-12,m-12),Q(m,m-12)),(Q(1,2)-2*m*m,2*m*m,0,0))
    b=(Q(1,6),Q(1,3)-Q(1,m**3),Q(1,3),Q(1,6),Q(1,m**3))
    with G.context(precision=q):
        V=tuple(tuple(Q(G.mpfr(x))for x in row)for row in A),tuple(Q(G.mpfr(x))for x in b)
    for d,n,key in [(3,True,'exactNativeMixedFinal'),(4,False,'exactNativeLinearFinal')]:
        _,v,_=AR.stepper(P(d,n),V,q)(0,[0]*d,1)
        assert tuple(map(Q,v))==tuple(map(Q,c[key])),(q,n)
print('PASS independent MPFR direct Butcher outputs:',len(data)*2,'exact dyadic states')
