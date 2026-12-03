#!/usr/bin/env python3
"""Denominator-free first-nonmask quartic defect and both exact prefix minors."""
from itertools import permutations,product
from sys import argv
assert argv[1:] in ([],['direct'])

def evaluate(a,s,t):
    p=-3*a*a+5*(s+t)*a-10*s*t
    K=5*(2*t-a)
    return [[10*t**3,K*(s*s-t*s),a*a-t*a],
            [15*t**4,K*(s**3-t*t*s),a**3-t*t*a],
            [18*t**5,K*(s**4-t**3*s)+p*s*(s-t)*(s-a),a**4-t**3*a]]

def repeated(g,t):
    a=2*t
    q=[a*a-t*a,a**3-t*t*a,a**4-t**3*a]
    return [[10*t**3,q[0],q[0]],
            [15*t**4,q[1],q[1]],
            [18*t**5,q[2]-g,q[2]]]

if argv[1:]==['direct']:
    from fractions import Fraction as F
    def det(A):
        return sum((-1)**sum(s[i]>s[j] for i in range(3) for j in range(i+1,3))*
                   A[0][s[0]]*A[1][s[1]]*A[2][s[2]]
                   for s in permutations(range(3)))
    def integrate(poly,x):
        return sum(F(c,i+1)*x**(i+1) for i,c in enumerate(poly))
    # Every polynomial residual in a,s,t has total degree at most 11.
    for a,s,t in product(range(-5,7),repeat=3):
        w=30*a*s*t**3*(s-a)*(t-a)**4*(s-t)
        assert det(evaluate(a,s,t))==w
        assert integrate((0,a*t,-a-t,1),a)==F(a**3*(2*t-a),12)
        q=(0,-a*s*t,a*s+a*t+s*t,-a-s-t,1)
        assert integrate(q,a)==F(a**3*(-3*a*a+5*(s+t)*a-10*s*t),60)
    # Repeated-clock determinant has total degree at most seven.
    for g,t in product(range(-3,5),repeat=2):
        assert det(repeated(g,t))==30*g*t**6
else:
    from fractions import Fraction
    class Z:
        def __init__(self,x=0):
            if isinstance(x,Z): self.x=x.x
            elif isinstance(x,(int,Fraction)):self.x={(0,0,0):x} if x else {}
            else:self.x={m:n for m,n in x.items() if n}
        def __add__(a,b):
            q=a.x.copy()
            for m,n in Z(b).x.items():q[m]=q.get(m,0)+n
            return Z(q)
        __radd__=__add__
        def __neg__(a):return Z({m:-n for m,n in a.x.items()})
        def __sub__(a,b):return a+-Z(b)
        def __rsub__(a,b):return Z(b)+-a
        def __mul__(a,b):
            c={}
            for u,s in a.x.items():
                for v,t in Z(b).x.items():
                    m=tuple(x+y for x,y in zip(u,v))
                    c[m]=c.get(m,0)+s*t
            return Z(c)
        __rmul__=__mul__
        def __pow__(a,k):
            assert k>=0
            r=Z(1)
            for j in range(k):r=r*a
            return r
        def __eq__(a,b):return a.x==Z(b).x
    a,s,t=(Z({tuple(int(i==j) for i in range(3)):1}) for j in range(3))
    def det(M):
        q,r,s=M[0];u,v,w=M[1];a,b,c=M[2]
        return q*(v*c-w*b)-r*(u*c-w*a)+s*(u*b-v*a)
    assert det(evaluate(a,s,t))==30*a*s*t**3*(s-a)*(t-a)**4*(s-t)
    assert det(repeated(a,t))==30*a*t**6
    def ip(vals,x):
        return sum(c*Fraction(1,i+1)*x**(i+1) for i,c in enumerate(vals))
    assert ip((0,a*t,-a-t,1),a)==a**3*(2*t-a)*Fraction(1,12)
    assert ip((0,-a*s*t,a*s+a*t+s*t,-a-s-t,1),a)==a**3*(-3*a*a+5*(s+t)*a-10*s*t)*Fraction(1,60)

print('True first-row primitives, scaled distinct-clock minor, and repeated-clock minor verified.')
