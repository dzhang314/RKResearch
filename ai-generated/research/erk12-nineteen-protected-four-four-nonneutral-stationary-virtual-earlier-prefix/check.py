"""Exact fixed root and square gates; certified real signs of all discriminants."""
from pathlib import Path
import sys
from itertools import permutations
from math import prod
from flint import arb,ctx
sys.path.insert(0,str(Path(__file__).resolve().parents[1] /
        'erk12-nineteen-protected-four-four-neutral-complementary-paired-p-sixteen-complete'))
from lobatto import K,roots,mod,monic,ev
from polynomial import T,P0,ONE
ctx.prec=256
places=mod.complex_roots()
assert len(places)==8 and all(e==1 and v.imag.is_zero() for v,e in places)
place,=[v.real for v,e in places if v.real>arb(17)/10 and v.real<arb(18)/10]
def real(c):return ev([arb(k) for k in c.w.coeffs()],place)
rr=sorted(roots,key=lambda z:float(real(z)))
assert all(real(x)<real(y) for x,y in zip(rr,rr[1:]))
total=0;excluded=set()
for il,ie in permutations(range(5),2):
    a,e=rr[il],rr[ie];p=P0(monic(r for r in rr if r!=a and r!=e))
    for r in (a,e):
        assert all(r/2!=s for s in [K(0),*rr,K(1)])
        assert p(r) and p(r/2) and p(r)+4*p(r/2)
    t=a/2;assert p(e)!=p(t)*(e/t)**2*(2-e/t)
    pol=P0([v*t**k for k,v in enumerate(p.c)])/p(t)
    H=pol-T**2*(2-T);assert H.degree()==3
    Q,rem=H.div(T-1);assert not rem;Q=Q/Q.c[-1]
    assert Q.degree()==2 and Q.gcd(pol)==ONE
    assert all(Q(K(x)) for x in [0,1,2,e/t,K(1)/t])
    dd=Q.c[1]**2-4*Q.c[0];val=real(dd);assert val>0 or val<0
    h2=H(K(2));der=P0([v*(k+1) for k,v in enumerate(H.c[1:])])
    psi=(-2-der(K(2))/h2)/3;assert psi
    R=p(a)/p(t);k=-(R+4)/(3*psi);assert k and k+4 and k!=R
    # Verify the unique coefficient of the square at both raw rows.
    amt=-3*k
    for v in (K(-4),k):assert v*v-R*v==amt*(-(4+v)/3-psi*v)
    if val<0:excluded.add((ie+1,il+1))
    num=2 if val>0 else 0;total+=num
    print(f"PASS earlier={ie+1}, later={il+1}: fixed collision/square gates, discriminant {'positive' if num else 'negative'}, {num} normalized prefixes.")
assert excluded=={(3,2),(4,2),(5,2)} and total==34
print("PASS all 20 fixed pairs, 34 ordered real prefix candidates; the only continuous prefix parameter is the nonzero c2.")
