"""Independent actual quartic fit and exact symbolic d3 residue."""
from pathlib import Path
import sys
p=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(p/'erk12-beta-off-reference-four-tail-pca'))
from attach_pca import *
import sympy as sp
X,A,B,D,k,X0=sp.symbols('X A B D k X0')
B1=lambda q:(1+2*q)/3
B2=lambda q:(1+2*q+3*q*q)/6
W=(B2(X)-1)*B+2*A*(A-B)/D
gate=(1-B1(X))*B-A*(A-B)/D
assert not sp.cancel(W+2*gate-B*(1-X)**2/2)
if __name__=='__main__':
    a,c,b,p,s0,s1=full_pair()
    d=real_root()
    Q0=out(a,[u*v*v for u,v in zip(p,c,strict=True)])
    w=[u-v*(1-x)*B2(x)/2 for u,v,x in zip(Q0,p,c,strict=True)]
    ix=[0,7,8,*range(10,19)]
    nu=lambda i:1/prod(c[i]-c[j]for j in ix if j!=i)
    ii=range(14,19) # d4, then all four untouched ordinary tail columns.
    fit,piv=solve_rect([[c[i]**j for j in range(5)]for i in ii],[w[i]/nu(i)for i in ii],5)
    residue=(w[13]/nu(13)-ev(fit,c[13]))/prod(c[13]-c[j]for j in range(15,19))
    target=d['H']*(1-d['d3'])**2/2
    assert residue.sign()and target.sign()and contains0(residue-target)
    print('Actual original quartic fit on d4 and four untouched tails:',residue.show(),flush=True)
    print('Exact d3 next quotient residual B*(1-d3)^2/2:',target.show(),flush=True)
