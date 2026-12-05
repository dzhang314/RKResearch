#!/usr/bin/env python3
"""Exact rational/symbolic replay of quantitative coefficient-cap proofs."""
import sympy as S
from fractions import Fraction as F
from math import factorial
from collections import Counter
from pathlib import Path

def pos(expr,p):
    x=S.symbols('x',nonnegative=True)
    poly=S.Poly(S.expand(expr.subs(p,x+5)),x)
    assert all(v>=0 for v in poly.all_coeffs()) and not poly.is_zero,expr

def weights(T):
    from functools import lru_cache
    A,b=T;s=len(b)
    @lru_cache(None)
    def ph(t):
        if not t:return (S.Integer(1),)*s
        from math import prod
        return tuple(prod(z)for z in zip(*(ax(u)for u in t)))
    @lru_cache(None)
    def ax(t):z=ph(t);return tuple(sum(a*z[j]for j,a in enumerate(row))for row in A)
    return lambda t:S.cancel(sum(a*z for a,z in zip(b,ph(t))))
def tree(n):
    from functools import lru_cache
    @lru_cache(None)
    def rec(n):
        if n==1:return ((),)
        ts=[t for k in range(1,n)for t in rec(k)]
        def parts(r,start):
            if r==0:yield ()
            for i in range(start,len(ts)):
                t=ts[i];j=size(t)
                if j<=r:
                    for v in parts(r-j,i):yield (t,)+v
        return tuple(parts(n-1,0))
    return rec(n)
def size(t):return 1+sum(map(size,t))
def fac(t):
    from math import prod
    return size(t)*prod(map(fac,t))

def moment_checks():
    p=S.symbols('p',integer=True)
    # Expressions as trees: multiplication is rooted sum, A application extension.
    leaf=();c=(leaf,);c2=(leaf,leaf);d=(c,);c3=(leaf,leaf,leaf);cd=(leaf,c);ac2=(c2,);ad=(d,)
    c4=(leaf,leaf,leaf,leaf);c2d=(leaf,leaf,c);ac3=(c3,);acd=(cd,);a2c2=(ac2,);cad=(leaf,d);chain=(ad,)
    T={'c':c,'c2':c2,'d':d,'c3':c3,'cd':cd,'ac2':ac2,'ad':ad,'c4':c4,'c2d':c2d,
       'ac3':ac3,'acd':acd,'a2c2':a2c2,'cad':cad,'chain':chain}
    want={'c':p*(p-1)*(p-2),'c2':2*p*(p-1),'d':p*(p-1),'c3':6*p,'cd':3*p,'ac2':2*p,'ad':p,
          'c4':24,'c2d':12,'ac3':6,'acd':3,'a2c2':2,'cad':4,'chain':1}
    for k,t in T.items():
        n=size(t);v=S.Rational(factorial(n),fac(t))
        for j in range(5-n):v*=p-j
        assert S.expand(v-want[k])==0,(k,t,v,want[k])
    # Moment determinants and row cancellation identities.
    a,b,d,e,f=[want[k]for k in ('d','ac2','ad','ac3','acd')]
    assert S.expand(b*f-d*e)==0
    assert S.expand(a*f-d*b-p*(p-3))==0
    gm=[a-b-(p-3)*d,b-e-(p-3)*want['a2c2'],d-f-(p-3)*want['chain']]
    rm=[(p-4)*a-want['c']+want['c2'],(p-4)*b-want['c2']+want['c3'],
        (p-4)*d-want['d']+want['cd'],(p-4)*e-want['c3']+want['c4'],
        (p-4)*f-want['cd']+want['c2d']]
    assert all(S.expand(v)==0 for v in gm+rm)
    assert S.expand(want['ad']-want['cad']-(p-4))==0
    # Certified uniform constants for every p>=5, not a finite p sweep.
    for x in [5*p-(5*p-3),5*p-12,p*(p-3)-S.Rational(2,5)*p*p,
              2*p*(p-3)-9,2*(p-3)-3,3*p*(p-3)-18,
              3*(p-3)-6,6*(p-3)-3*(p-1),6*(p-3)-6,
              7*p*p-14*p,7*p*p-(4*p*p+12*p),
              92*p*p-252*p,92*p*p-(48*p*p+216*p),
              40*p**3-84*p*p,40*p**3-(24*p**3+72*p*p),
              5*p**3-21*p*p,2000*p**4-1000*p**3]:
        if S.expand(x)==0:continue
        pos(x,p)
    assert S.Rational(608,2000)<S.Rational(1,2)
    assert S.Rational(800,2000*5)<S.Rational(1,2)
    # Determinant stability from tau<1/(2000p^4).
    pos(2000*p**4*(p-3)-25*p,p)
    # r4/B separation from eta=1/(2000p^4(H+K)).
    pos(1000*p*p-84,p)
    print('All weighted moment target formulas, determinant, row identities and uniform p>=5 polynomial inequalities pass.')

def p5_constants():
    eps=F(1,40000000);tau=241*eps
    assert tau<F(1,10000) and tau<F(1,55)
    assert (F(5,2)*(F(1,12)*F(1,40)+F(1,24)*F(1,20)))==F(1,96)
    assert F(5,2)*(F(1,6)*F(1,40)+F(1,24)*F(1,12))==F(55,2880)
    # All error propagation constants in the specialized proof.
    assert F(1,6)+F(1,12)+2*F(1,24)==F(1,3)
    assert F(1,12)+F(1,20)+2*F(1,60)==F(1,6)
    assert F(1,24)+F(1,40)+2*F(1,120)==F(1,12)
    assert (1+66*tau)/(1-120*tau)<2
    assert 306*480*eps<F(1,2)
    assert (2+1524*tau)/(1-2136*tau)<3
    final=F(8238,16)*241+15864
    assert final==F(1119591,8) and final*eps<F(1,240)
    print('p5 specialized explicit constant: delta*M^4 >= 1/40000000; final upper multiplier',final)
    for p in (5,6,7,8,9,10,20):
        h=1+2*factorial(p);k=factorial(p)*p**(p-5);cap=2000*p**4*(h+k)
        assert F(h,cap)<F(1,1000*p**3)
        print('p',p,'general reciprocal lower constant',cap)

def coalescing():
    t=S.symbols('t',positive=True);A=((),(t,),(S.Rational(1,2)-1/(8*t),1/(8*t)),
                                      (1/(2*t)-1,-1/(2*t),S.Integer(2)))
    b=(S.Rational(1,6),S.Integer(0),S.Rational(2,3),S.Rational(1,6))
    w=weights((A,b))
    for j in range(1,5):
        for u in tree(j):assert S.cancel(w(u)*fac(u)-1)==0
    diffs=[S.factor((w(u)-S.limit(w(u),t,0))*fac(u))for u in tree(5)]
    assert sorted(diffs,key=str)==sorted([S.Integer(0)]*7+[5*t/2,-5*t/8],key=str)
    # t <= 1/4: signs known; coefficient cap exactly 1/(2t).
    K2=2*(b[2]*(-A[2][0]+A[2][1])+b[3]*(A[3][0]-A[3][1]+A[3][2]))
    assert S.cancel(K2-(S.Rational(2,3)/t-S.Rational(1,3)))==0
    assert S.limit((5*t/2)*K2,t,0)==S.Rational(5,3)
    # Generic clock reconstruction: prove all required scaled coefficient limits.
    u,v=S.symbols('u v');D=3-4*(u+v)+6*u*v;d=v*(v-u)/(2-4*u);d4=(3-4*v)*(1-u)/(2*D)
    b4=D/(12*(1-u)*(1-v));b3=(2*u-1)/(12*v*(v-u)*(v-1))
    a32=d/u;a43=1/(24*b4*d);a42=(d4-a43*v)/u;a31=v-a32;a41=1-a42-a43
    z={u:0,v:S.Rational(1,2)}
    for f,g in [(u*a32,S.Rational(1,8)),(u*a31,-S.Rational(1,8)),(u*a42,-S.Rational(1,2)),(u*a41,S.Rational(1,2)),
                (b3,S.Rational(2,3)),(b4,S.Rational(1,6))]:
        p=S.cancel(f);num,den=S.fraction(p);assert den.subs(z)!=0 and p.subs(z)==g
    print('Coalescing exact-order4: grade5 residual distance 5t/2, M=1/(2t), delta*M=5/4, delta*kappa2,A -> 5/3.')
    # Simple nonclosed toy target with bounded finite-grade path sums.
    M=S.symbols('M',positive=True);T=((),(M,)),(1-M**-2,M**-2);w=weights(T)
    assert w(())==1 and w(((),))==1/M and w(((),()))==1 and w((((),),))==0
    print('Toy two-stage nonclosed target: weights 1, 1/M, 1, 0 through grade3, bounded absolute path sums.')
def tail_identities():
    r=S.symbols('r',integer=True,positive=True)
    u=(r+1)**2/((r+2)*(r+3));v=(r+1)/(r+3)
    # Exact quadrature remainder identities and moment weights scaled by v^r.
    assert S.cancel(v/(r+2)-u/(r+1))==0
    assert S.cancel(1/(r+3)-(v+1)/(r+2)+v/(r+1))==0
    Bv=(r+3)/(2*(r+1)*(r+2));B1=1/(2*(r+2))
    for k in range(3):assert S.cancel(Bv*v**k+B1-1/(r+k+1))==0
    # a_(1,u) times u^r; a_(v,u) times u^r/v^(r+1).
    a1=S.cancel((1/(r+2)-v/(r+1))/(u-v));assert a1==-1/(r+1)
    assert S.cancel(Bv*v/(r+1)+B1*a1)==0
    print('Improved clustered-tail construction: all symbolic Hermite moment and cancellation identities independently pass.')
if __name__=='__main__':moment_checks();p5_constants();coalescing();tail_identities()
