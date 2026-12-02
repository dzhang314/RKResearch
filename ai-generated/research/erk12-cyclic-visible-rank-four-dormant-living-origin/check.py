#!/usr/bin/env python3
"""Exact QQ Hankel eliminations and exact Jacobi root/moment enclosures."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations

import sympy as s

X,x,y,u=s.symbols("X x y u")
J2=X**2-s.Rational(6,5)*x*X+s.Rational(3,10)*x**2
J3=X**3-s.Rational(12,7)*x*X**2+s.Rational(6,7)*x**2*X-s.Rational(4,35)*x**3


def moment(f,k):
    return s.expand(sum(c/s.Integer(d+k+1) for (d,),c in s.Poly(f,X).terms()))


def back(f,k):
    return s.expand(sum(c*sum(y**i for i in range(d+k+1))/(d+k+1)
                        for (d,),c in s.Poly(f,X).terms()))


def primitive(f,vs=(u,y,x)):
    p=s.Poly(f,*vs,domain=s.QQ)
    assert not p.is_zero
    d, integral=p.clear_denoms()
    c,q=integral.primitive()
    assert c*d!=0 and q*(s.Rational(c)/s.Rational(d))==p
    return q.as_expr()


def minors(R):
    m=[moment(X*(X-x)*(X-y)*R,k) for k in range(6)]
    M=s.Matrix([[m[k+j] for j in range(3)] for k in range(4)])
    return ([primitive(M[list(rs),:].det(method="domain-ge"))
             for rs in combinations(range(4),3)],
            [primitive(back(R,k)) for k in (0,1)])


def ladder(fs,degrees,gcd_degrees):
    G=s.Poly(0,x,domain=s.QQ)
    ds=[]
    gs=[]
    for f in fs:
        p=s.Poly(f,x,domain=s.QQ)
        assert not p.is_zero
        ds.append(p.degree())
        G=G.gcd(p)
        gs.append(G.degree())
    assert ds==degrees and gs==gcd_degrees and G==s.Poly(1,x,domain=s.QQ)
    return ds,gs


def algebra():
    for R in (J2,J3):
        for k in (1,2):
            assert sum(c*x**(d+k+1)/(d+k+1)
                       for (d,),c in s.Poly(R,X).terms()).expand()==0
    V,B=minors(J2)
    ds,gs=ladder([s.resultant(B[0],p,y) for p in (B[1],V[0])],[6,24],[6,0])
    print(f"n=2 y!=1: degrees {ds}, exact rational gcd ladder {gs}")
    V,B=minors(J3+u*J2)
    raw=s.Poly(s.resultant(*B,u),x,y,domain=s.QQ)
    div=s.Poly((y-1)**2,x,y,domain=s.QQ)
    F=raw.exquo(div)
    assert F*div==raw
    F=primitive(F.as_expr(),(x,y))
    inner=[primitive(s.resultant(v,b,u),(x,y))
           for v,b in ((V[0],B[0]),(V[0],B[1]),(V[1],B[0]))]
    ds,gs=ladder([s.resultant(F,p,y) for p in inner],[84,90,84],[84,66,0])
    print(f"n=3 y!=1: degrees {ds}, exact rational gcd ladder {gs}")


T4=(42,-84,56,-14,1)
T5=(132,-330,300,-120,20,-1)
D=10**12
FLOORS=(84888051860,265575603264,500000000000,734424396735,915111948139)
ROOTS=tuple((Q(1,2),Q(1,2)) if a==D//2 else (Q(a,D),Q(a+1,D)) for a in FLOORS)


def reval(coeff,x):
    z=Q(0)
    for a in coeff:
        z=z*x+a
    return z


def ipoint(x):
    return Q(x),Q(x)


def iadd(a,b):
    return a[0]+b[0],a[1]+b[1]


def isub(a,b):
    return a[0]-b[1],a[1]-b[0]


def imul(a,b):
    v=tuple(x*y for x in a for y in b)
    return min(v),max(v)


def imoment(k,ab,target):
    x=ROOTS[target]
    v=ipoint(0)
    for j,c in reversed(tuple(enumerate(ab))):
        v=iadd(imul(x,v),imul(ipoint(Q(1,k+j+1)),c))
    for _ in range(k+1):
        v=imul(x,v)
    return v


def boxes():
    A,B=[s.Poly.from_list(a,X,domain=s.QQ) for a in (T4,T5)]
    assert A.gcd(B)==s.Poly(1,X,domain=s.QQ)
    for T in (A,B):
        assert all(moment(X*(1-X)*T.as_expr(),k)==0 for k in range(T.degree()))
    for i,(a,b) in enumerate(ROOTS):
        assert 0<a<=b<1
        if a==b:
            assert a==Q(1,2) and reval(T5,a)==0
        else:
            assert reval(T5,a)*reval(T5,b)<0
        if i:
            assert ROOTS[i-1][1]<a
    print("y=1: exact X(1-X)-weighted Jacobi orthogonality, gcd 1, five disjoint roots")
    counts=Counter()
    for i,j in combinations(range(5),2):
        a,b=ROOTS[i],ROOTS[j]
        V=(imul(a,b),isub(ipoint(0),iadd(a,b)),ipoint(1))
        for target in range(5):
            m1,m2,m3=(imoment(k,V,target) for k in (1,2,3))
            lo,hi=isub(imul(m1,m3),imul(m2,m2))
            if lo>0:
                sign,gap=1,lo
            else:
                assert hi<0
                sign,gap=-1,-hi
            assert gap>Q(1,10**15)
            counts[target in (i,j),sign]+=1
    assert counts=={(True,1):14,(True,-1):6,(False,1):22,(False,-1):8}
    print("y=1: target in pair 14+/6-, target outside 22+/8-, all 50 |det| > 1e-15")


if __name__=="__main__":
    algebra()
    boxes()
