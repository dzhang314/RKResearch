"""Exact fixed clean diagonal and degree-six Radau cancellation guards."""
import sys
from math import comb
import sympy as S

mode=sys.argv[1]
x=S.symbols("x")
v=x**3-S.Rational(12,7)*x*x+S.Rational(6,7)*x-S.Rational(4,35)
if mode=="fast":
    moment=lambda f:sum(co/(k[0]+1) for k,co in S.Poly(f,x).terms())
else:
    moment=lambda f:S.integrate(f,(x,0,1))
assert all(moment(x**i*v)==0 for i in range(1,4))
assert 16*moment(v)==v.subs(x,0)
print("Exact normalized four-node Radau cubic and origin evaluation 1/16.")

L=[(-1)**(7-i)*comb(7,i)*comb(7+i,i) for i in range(8)]
D=[(i+1)*L[i+1] for i in range(7)]
for p,expected in ((1237,(22,439)),(1361,(1006,43))):
    def fval(coeff,z):
        a=0
        for c in coeff[::-1]: a=(a*z+c)%p
        return a
    DP=S.Poly(sum(d*x**i for i,d in enumerate(D)),x,modulus=p)
    assert len(D)==7 and D[-1]%p
    roots=[z for z in range(p) if not fval(D,z)] if mode=="fast" else [z for z in range(p) if int(DP.eval(z))%p==0]
    assert len(roots)==6 and all(z not in (0,1) for z in roots)
    one,two=1,1
    for a in roots:
        if mode=="fast":
            R=[0]*6
            R[5]=D[6]%p
            for j in reversed(range(5)): R[j]=(D[j+1]+a*R[j+1])%p
            assert (D[0]+a*R[0])%p==0
        else:
            q=DP.exquo(S.Poly(x-a,x,modulus=p))
            R=[int(q.nth(j))%p for j in range(6)]
        assert R[0] and fval(R,a)
        jp=lambda z,k:sum(co*pow(z,i+k+1,p)*pow(i+k+1,-1,p)
                           for i,co in enumerate(R))%p
        one=one*jp(a,1)%p
        for b in roots:
            if b!=a: two=two*(16*jp(b,0)-b*R[0])%p
    assert (one,two)==expected
    print(p,"diagonal product",one,"ordered Radau product",two)
print("Both fixed-grid obstruction guards and the diagonal normalization are nonzero.")
