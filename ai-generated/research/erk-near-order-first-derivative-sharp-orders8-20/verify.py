#!/usr/bin/env python3
"""Extend the order-seven exact mask/certificate replay to orders 8..20."""
from pathlib import Path
from contextlib import redirect_stdout
from io import StringIO
import runpy
import sympy as S

prior=Path(__file__).resolve().parent.parent/'erk-near-order-first-derivative-sharp-order7'/'verify.py'
with redirect_stdout(StringIO()):
    ns=runpy.run_path(str(prior))
a,d,u,v,x,X,Y=[ns[k] for k in ('a','d','u','v','x','X','Y')]
L2,L3,L20,L30=[ns[k] for k in ('L2','L3','L20','L30')]
E,certify_finite,certify_infinity=[ns[k] for k in ('E','certify_finite','certify_infinity')]
z,w=S.symbols('z w')

# Surviving factors give the quantitative regularization powers, exactly.
assert S.expand(L2.subs({X:x,Y:u})-(a-u)*(d-u)*(x-a)*(x-d))==0
k=(a-u)*(a-v)*(d-u)*(d-v)
for y in (u,v):
    assert S.expand(L3.subs({X:x,Y:y})-k*(x-v)*(x-a)*(x-d))==0

# Local pair support after the common outer prefix/suffix masks.
P=[(a,z),(d,z),(d,a),(w,z),(w,a),(w,d)]
def val(Q,p):
    return S.expand(Q.subs({X:p[0],Y:p[1]},simultaneous=True))
def support(Q):
    return [p for p in P if val(Q,p)!=0]

Q=(X-a)*(Y-a);T=(X-w)*(X-a);R=(X-w)*(Y-z)
assert support(Q)==[(d,z),(w,z),(w,d)]
assert support(T)==[(d,z),(d,a)]
assert support(R)==[(d,a)]
assert S.expand((d-w)*val(Q,(d,z))-(z-a)*val(T,(d,z)))==0
assert S.expand((a-z)*val(T,(d,a))-(d-a)*val(R,(d,a)))==0

Q=(Y-d)*(X-d);T=(Y-d)*(Y-z);R=(X-w)*(Y-z)
assert support(Q)==[(a,z),(w,z),(w,a)]
assert support(T)==[(d,a),(w,a)]
assert support(R)==[(d,a)]
assert S.expand((a-z)*val(Q,(w,a))-(w-d)*val(T,(w,a)))==0
assert S.expand((d-w)*val(T,(d,a))-(a-d)*val(R,(d,a)))==0
print('Exact surviving factors, both swapped support lists and four cross-endpoint ratios verified.')

h,N=S.symbols('h N',positive=True);p=h+N+2
a0=(h+1)/p
def Esymbolic(poly):
    return S.cancel(sum(c*h/(h+j)*S.rf(h+1,i+j)/S.rf(h+N+1,i+j)
                        for (i,j),c in S.Poly(poly,X,Y).terms()))
D=(X-a0)*(Y-a0)-a0*(X-1)*(X-a0+Y)
assert S.cancel(Esymbolic(D)-(N*h*(h+2)-1)/((h+N+1)*p*p))==0
assert S.expand(D-(1-a0)*X*Y+a0*X**2-a0**2*X)==0
D=X-Y-(X-1)
assert S.expand(D-(1-Y))==0
Kscaled=S.cancel(p*(p-1)*Esymbolic(L20))
t=S.symbols('t')
for axis,other in [(a,d),(d,a)]:
    lead=S.Poly(Kscaled,axis).coeff_monomial(axis**2).subs(other,t)
    assert S.cancel(lead-p*((p-1)*t*t-(2*h+1)*t+h))==0
    assert S.cancel(S.discriminant(lead,t)-p*p*(1-4*h*N))==0
print('Both swapped-mask ideal contradictions and the infinity discriminant verified for general h,N.')

count=0
for p in range(8,21):
    for h in range(2,p-3):
        N=p-h-2
        K=E(L20,h,N);K1=E(L30,h-1,N)
        K2=E(L30,N-1,h).subs({a:1-d,d:1-a},simultaneous=True)
        G=[S.Poly(S.together(f).as_numer_denom()[0],a,d).primitive()[1]
           for f in (K,K1,K2)]
        targets=[S.Poly((a-1)*(p*a-h-1),a,d),S.Poly((a-1)*d,a,d),
                 S.Poly(d*(p*d-h-1),a,d)]
        cols,terms=certify_finite(G,targets)
        assert cols==58
        assert S.Poly(K,a,d).coeff_monomial(a*a*d*d)==1
        assert certify_infinity(G,a,d) and certify_infinity(G,d,a)
        count+=1
    print(f'Order {p}: {p-5} size pairs, all finite combinations and infinity coprimalities verified.')
assert count==117
print(f'Total {count} size pairs; {3*count} finite polynomial identities, {2*count} infinity Bezout identities, {count} double-infinity leading coefficients.')
