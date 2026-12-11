#!/usr/bin/env python3
"""Exact moving-pencil exclusion of three clean primitive contacts."""
import sys
import sympy as s

direct = len(sys.argv) > 1 and sys.argv[1]=="direct"
x,a,t = s.symbols("x a t")
L7 = s.legendre(7,2*x-1)
K6 = s.cancel((s.legendre(6,2*x-1)-L7)/(1-x))
K7 = s.cancel((L7-s.legendre(8,2*x-1))/(1-x))
assert s.degree(s.gcd(K6,K7),x)==0
assert s.expand(K7-s.Rational(7,8)*K6-s.Rational(15,4)*L7)==0
assert s.degree(s.gcd(K6,L7),x)==0
N = K6.subs(x,a)*K7-K7.subs(x,a)*K6
if direct:
    def dq(poly):
        p=s.Poly(poly,x)
        return s.Add(*(p.nth(i)*sum(x**j*a**(i-1-j) for j in range(i))
                       for i in range(1,p.degree()+1)))
    R=s.expand(K6.subs(x,a)*dq(K7)-K7.subs(x,a)*dq(K6))
    p=s.Poly(R,x)
    J=sum(p.nth(i)*x**(i+1)/s.Integer(i+1) for i in range(7))
else:
    R=s.Poly(N,x,domain=s.QQ[a]).exquo(s.Poly(x-a,x,domain=s.QQ[a])).as_expr()
    J=s.integrate(R,x)
    J-=J.subs(x,0)
assert s.expand((x-a)*R-N)==0
assert s.degree(R,x)==6
assert s.expand(s.diff(J,x)-R)==0 and J.subs(x,0)==0

if direct:
    rr=s.Poly(R,x,domain=s.QQ[a])
    vals=[s.resultant(rr,s.Poly(J+k*L7,x,domain=s.QQ[a])) for k in range(7)]
    S=s.Poly(s.interpolate([(k,v) for k,v in enumerate(vals)],t),t,domain=s.QQ[a])
else:
    S=s.Poly(s.resultant(s.Poly(R,x,domain=s.QQ[a,t]),
                        s.Poly(J+t*L7,x,domain=s.QQ[a,t])),t,domain=s.QQ[a])
assert S.degree()==6 and [s.degree(c,a) for c in S.all_coeffs()]==[42,48,54,60,66,72,78]
assert s.degree(s.gcd_list(S.all_coeffs()),a)==0
L=L7.subs(x,a)
if direct:
    ss=s.subresultants(S,S.diff())
    assert [p.degree() for p in ss]==list(range(6,-1,-1))
    g=s.Poly(0,a,domain=s.QQ)
    for p in ss[-2:]:
        for c in p.all_coeffs():
            g=s.gcd(g,s.Poly(c,a,domain=s.QQ))
    assert g.degree()==271
    assert g.monic()==(s.Poly(a-1,a,domain=s.QQ)**40*s.Poly(L,a,domain=s.QQ)**33).monic()
else:
    disc=s.Poly(s.discriminant(S),a,domain=s.QQ)
    assert disc.degree()==570
    residual=disc.exquo((s.Poly(a-1,a,domain=s.QQ)**60*s.Poly(L,a,domain=s.QQ)**30))
    assert residual.degree()==300
    assert s.gcd(residual,s.gcd(residual.diff(),residual.diff().diff())).degree()==0
print("Moving pencil: three distinct simultaneous primitive contacts excluded outside L7(a)=0.")

# Fixed simple-root roles when the entire terminal scalar is L7.
coeff=[int(s.Poly(L7,x).nth(i)) for i in range(8)]
def eval_mod(c,r,p):
    z=0
    for u in reversed(c):
        z=(z*r+u)%p
    return z
for p, expected in ((643,326),(673,125)):
    roots=[r for r in range(p) if eval_mod(coeff,r,p)==0]
    assert len(roots)==7 and coeff[-1]%p
    prod=1
    count=0
    for b in roots:
        if direct:
            # Independent modular synthetic division and Horner integration.
            q=[0]*7
            q[-1]=coeff[-1]%p
            for i in range(5,-1,-1):
                q[i]=(coeff[i+1]+b*q[i+1])%p
            assert (coeff[0]+b*q[0])%p==0
        else:
            q0=s.Poly(L7,x,modulus=p).exquo(s.Poly(x-b,x,modulus=p))
            q=[int(q0.nth(i))%p for i in range(7)]
        prim=[0]+[q[i]*pow(i+1,-1,p)%p for i in range(7)]
        for r in roots:
            if r==b:
                continue
            z=eval_mod(prim,r,p)
            assert z
            prod=prod*z%p
            count+=1
    assert count==42 and prod==expected
print("Fixed L7 pencil: 42 ordered primitive roles in each split place, products 326 and 125.")
