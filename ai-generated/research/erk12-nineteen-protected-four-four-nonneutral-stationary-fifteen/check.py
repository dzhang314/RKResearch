"""Exact field replay of both physical-13 selectors with the fixed failure at 15."""
from itertools import permutations
from pathlib import Path
import sys
from sympy import symbols, factor
sys.path.insert(0,str(Path(__file__).resolve().parents[1] /
        'erk12-nineteen-protected-four-four-neutral-complementary-paired-p-sixteen-complete'))
from lobatto import K, roots, monic, ev, J
from polynomial import P0, T, ONE

r,u,A,F0,F1=symbols('r u A F0 F1')
cross=r*(3-2*r)*(u-A)*(u*F0-F1)+(r*u-A)*(F1-r*u*F0)
n=A*F1
d=3*F0*u**2-2*(A*F0+F1)*u+2*A*F1
assert factor(cross-(r-1)*(n-r*d))==0
print("PASS symbolic two-successor elimination, guards p(u), r, u and r-1.")
for later,earlier in permutations(range(5),2):
    a=1-roots[later]; b=1-roots[earlier]
    p=monic(1-R for k,R in enumerate(roots) if k not in (later,earlier))
    assert a and b and a!=b and p[0] and ev(p,a)
    for D,which in [(b,'earlier-failure'),(a,'compensated-raw')]:
        e=J([K(0)]+p,D)/(a*ev(p,a)); o=(J(p,D)-e*ev(p,a))/p[0]
        m=[D**(k+1)/(k+1)-e*a**k-(o if k==0 else 0) for k in range(5)]
        assert not sum(c*x for c,x in zip(p,m))
        assert not sum(c*x for c,x in zip(p,m[1:]))
        F0=D**4/12-a*D**3/6; F1=D**5/20-a*D**4/12; n=a*F1
        assert n
        d=P0([2*n,-2*(a*F0+F1),3*F0])
        h=sum(c*(T*n)**k*d**(3-k) for k,c in enumerate(p))-n**2*(3*d-2*n)*P0(p)
        h,rem=h.div(d-n); assert not rem
        g=[m[k+2]*d-m[k+1]*(d+n)*T+m[k]*n*T**2 for k in range(3)]
        k=g[0]*g[2]-g[1]**2
        assert h.degree()==4 and k.degree()==6 and h.gcd(k)==ONE
        print(f"PASS {later} {earlier} {which}: nonzero fixed guards, exact division, gcd(4,6)=1.")
print("PASS all 20 ordered root pairs in both genuinely different input orientations.")
