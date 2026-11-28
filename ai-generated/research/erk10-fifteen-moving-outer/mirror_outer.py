#!/usr/bin/env python3
"""Two symmetric moving outer ansätze, exact rational elimination."""
from replay import *
x=y-S.Rational(1,2)
W=lambda P:I((1-y)*P)
def nf(p):return S.Poly(p,c,domain=S.QQ).clear_denoms(convert=True)[1].primitive()[1]
def rational_factors(p):
    roots=[]
    for q,e in S.factor_list(nf(p))[1]:
        if q.degree()==1:
            z=-q.nth(0)/q.nth(1)
            print('  root',z,'mult',e)
            roots.append(z)
        else:
            p=next((p for p in S.primerange(2,400) if q.LC()%p and all(q.eval(a)%p for a in range(p))),None)
            print('  degree',q.degree(),'mult',e,'rootless prime',p, q.as_expr())
            assert p is not None
    return roots
def cubic():
    a,b=W(J(M)*x**3),W(J(M)*x)
    print('symmetric triple pivot',S.factor(b),'rhs',S.factor(a))
    assert S.gcd(S.Poly(a,c),S.Poly(b,c)).degree()==0
    u=S.expand(b*x**3-a*x)
    B0,B1,C0,C1=(W(u*P) for P in (M,y*M,H,y*H))
    P=nf(B1*C0-B0*C1)
    print('symmetric triple pressure',S.factor(P.as_expr()))
    for z in rational_factors(P):
        if z==0:continue
        print('  exact squared radius at',z,S.factor((a/b).subs(c,z)), 'f pivot',B0.subs(c,z))
def quartic():
    a,b,d=(W(x**n*M) for n in (2,0,4))
    e,g,h=(W(x**n*H) for n in (2,0,4))
    delta=S.expand(a*g-b*e); un=S.expand(b*h-d*g); vn=S.expand(d*e-a*h)
    g0=S.gcd(S.gcd(S.Poly(delta,c),S.Poly(un,c)),S.Poly(vn,c))
    print('symmetric quartet pivot',S.factor(delta),'common pivot loss',S.factor(g0.as_expr()))
    rational_factors(g0)
    T=S.expand(delta*x**4+un*x*x+vn)
    P=T.subs(y,f)
    U,re=S.div(T-P,y-f,y)
    assert re==0
    B=W(U*J(M))
    R=S.resultant(P,B,f)
    P0=S.Poly(R,c); F0=S.factor_list(P0)[1]
    print('symmetric quartet resultant degree',P0.degree(),[(p.degree(),n)for p,n in F0])
    # Known paid delta is omitted from the f-resultant only after explicit check.
    kept=S.prod(q.as_expr() for q,_ in F0 if S.rem(S.Poly(delta,c),q)!=0)
    for z in rational_factors(kept):
        if z in (0,1):continue
        t=S.Poly(T.subs(c,z),y)
        print('  exact quartic at',z,S.factor(t.as_expr()),'f gcd',S.gcd(S.Poly(P.subs(c,z),f),S.Poly(B.subs(c,z),f)))
if __name__=='__main__':cubic();quartic()
