"""Rank-free moment gate and true fourth predecessor obstructions."""
from math import prod
from fractions import Fraction
from sympy import QQ, Poly, factor
from sympy.polys.fields import field

def four_moments():
    F,t,w,x,y=field('t w x y',QQ)
    O=F(1)
    L=[O,t,w,x]
    N=[prod((y-v for j,v in enumerate(L) if j!=i),start=O)for i in range(4)]
    d=[prod((u-v for j,v in enumerate(L)if j!=i),start=O)for i,u in enumerate(L)]
    for m in range(1,5):
        gamma=[]
        for p,u in zip(N,L):
            a=Poly(p.numer.as_expr(),y.as_expr()).nth(m-1)
            gamma.append(F(a)/u)
        for k in range(1,5):
            assert sum(g*u**k/v for g,u,v in zip(gamma,L,d))==(1 if m==k else 0)
    s1=sum(L)
    s2=sum(a*b for i,a in enumerate(L)for b in L[:i])
    s3=sum(a*b*c for i,a in enumerate(L)for j,b in enumerate(L[:i])for c in L[:j])
    E=prod((y-u for u in L),start=O)
    Q=y*y-s1*y+s2
    assert E==y*y*Q-s3*y+t*w*x
    # m=2 necessary genuine f/Y projection on the old+s,t,w donors.
    D=prod((y-u for u in L[:3]),start=O)
    p,q=[Poly(a.numer.as_expr(),y.as_expr())for a in (y*Q,D)]
    assert factor(p.rem(q).nth(2)+x.as_expr())==0
    assert Poly((y*y*Q-s3*y+t*w*x).numer.as_expr(),y.as_expr()).rem(q).is_zero
    assert Fraction(1,5)-Fraction(1,4)==-Fraction(1,20)
    assert Fraction(1,4)-Fraction(1,3)==-Fraction(1,12)
    print('All four exact barycentric moment profiles and both original quadrature contradictions')

def actual_rank():
    F,s,t,w,b=field('s t w b',QQ)
    a=s*s/2
    v=(t*t/2-b)/s
    fs,ft=-a/2,-b/2
    es,et=a-s**3/3,b+v*s*s-t**3/3
    assert es*ft-et*fs==s*s*(t*t*(3*s-2*t)-2*s*b)/24
    af=(s*t+3*s*w-2*t*t)/(3*(3*s-2*t))
    ag=s*(5*s*t-3*s*w-4*t*t+3*t*w)/(3*(3*s-2*t))
    U=-t*w*w/4+(2*t-s)*w**3/(12*s)
    G=(s+t)*w**3/3-s*t*w*w/2-w**4/4
    assert af*G-ag*U==s*w*w*(s-w)*(t-w)**2/(4*(3*s-2*t))
    assert -t*t*(3*s-2*t)/(4*s)+t**3/(4*s)==3*t*t*(t-s)/(4*s)
    print('Original first-two cubic rank and third quartic rank cross; m=2 forces t=s or x=0')

if __name__=='__main__':
    four_moments()
    actual_rank()
