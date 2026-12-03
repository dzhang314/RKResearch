#!/usr/bin/env python3
"""Two exact arithmetic views of the Jacobi and genuine inverse calibration formulas."""
from fractions import Fraction as F
from itertools import product
import sys

mode = sys.argv[1]

# Fast: coefficient construction, Cramer's rule and polynomial remainders.
def mul(a, b):
    out = [F(0)] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            out[i+j] += ai*bj
    return out

def integ(p):
    return [F(0), *(q/i for i,q in enumerate(p,1))]

def moment(p, a):
    return sum(q * a**(i+1) / (i+1) for i,q in enumerate(p))

def rem(p, d):
    p = list(p)
    while len(p) >= len(d):
        c = p.pop()/d[-1]
        for j in range(len(d)-1):
            p[len(p)-len(d)+1+j] -= c*d[j]
    return p

def jacobi_coeff(a):
    end = [F(0), -a, F(1)]
    m = [moment([F(0)]*i+end,a) for i in range(4)]
    det = m[0]*m[2]-m[1]**2
    assert det > 0
    s = (m[0]*m[3]-m[1]*m[2])/det
    t = (m[1]*m[3]-m[2]**2)/det
    assert (s,t) == (a,a*a/5)
    q = [t,-s,F(1)]
    p = mul(end,q)
    ip = integ(p)
    assert ip == [z/10 for z in mul([F(0),F(0),F(1)],mul([-a,F(1)],mul([-a,F(1)],[-a,F(2)])))]
    # The primitive and the smaller guarded primitive do not share a root
    # with q: check the actual exact linear residuals, and substitution of
    # their only zero into q (no choice of the square-root embedding).
    for value, scale in [(ip,a**4/250), ([-a**4/12,a**3/6],a**3/12)]:
        assert rem(value,q)==[-a*scale,2*scale]
        assert q[0]+q[1]*(a/2)+(a/2)**2 == -a*a/20
    assert q[0]>0 and q[0]+q[1]*a+a*a>0 and q[0]+q[1]*(a/2)+(a/2)**2<0

# Direct: exact one-dimensional Newton elimination, analytic moments of
# x(a-x), and evaluation in the ordered quadratic pair Q(sqrt(5)).
def plus(x,y):return x[0]+y[0],x[1]+y[1]
def times(x,y):return x[0]*y[0]+5*x[1]*y[1],x[0]*y[1]+x[1]*y[0]
def scl(k,x):return k*x[0],k*x[1]
def pw(x,n):
    z=(F(1),F(0))
    for _ in range(n):z=times(z,x)
    return z

def jacobi_direct(a):
    levels = [a**(j+3)/((j+2)*(j+3)) for j in range(4)]
    q1=-(levels[3]-levels[1]*levels[2]/levels[0])/(levels[2]-levels[1]*levels[1]/levels[0])
    q0=-(levels[2]+q1*levels[1])/levels[0]
    assert (q1,q0)==(-a,a*a/5)
    for sign in [-1,1]:
        z=(a/2,sign*a/10)
        assert 2<3 and 2**2<5<3**2
        assert a/2-3*a/10>0 and a/2+3*a/10<a
        assert plus(pw(z,2),plus(scl(q1,z),(q0,F(0)))) == (0,0)
        c=[F(0),-a*q0,q0-a*q1,q1-a,F(1)]
        total=(F(0),F(0))
        for j,v in enumerate(c,1):
            total=plus(total,scl(v/j,pw(z,j)))
        fact=scl(F(1,10),times(pw(z,2),times(pw(plus(z,(-a,0)),2),plus(scl(2,z),(-a,0)))))
        component=(F(0),sign*a**5/1250)
        assert total==fact==component and total!=(0,0)
        # Independently integrate the small cubic and evaluate at this root.
        prim=plus((a**4/4-a**4/3,0),scl(-a**3/3+a**3/2,z))
        assert prim==(0,sign*a**4/60) and prim!=(0,0)

for a in (F(1), F(5,31), F(18,7), F(39,50)):
    (jacobi_direct if mode=="direct" else jacobi_coeff)(a)
print("Four exact positive target scales, both Jacobi embeddings, both guarded primitives.")

def inv_checks(s,t,b):
    if mode=="direct":
        # Schur elimination of the two literal weighted donor masses.
        at=(b*t**3/3-s*b*t**2/2)/(t*t-s*t)
        ass=(b*t**2/2-t*at)/s
    else:
        det=s*t*t-t*s*s
        ass=(b*t*t/2*t*t-t*b*t**3/3)/det
        at=(s*b*t**3/3-b*t*t/2*s*s)/det
    assert s*ass+t*at == b*t*t/2
    assert s*s*ass+t*t*at == b*t**3/3
    r=(s**3/6)*ass
    assert r == b*s*s*t**3/(36*(t-s)) and r!=0
    e4=s**3*ass+t**3*at-b*t**4/4
    assert e4/r==3*(t-2*s)*(t-s)/(s*s)
    first_pivot=b*s**3/6
    assert (b*s**4/2-b*s**4/4)/first_pivot==3*s/2
    assert (b*s**5/2-b*s**5/5)/first_pivot==9*s*s/5

cases=0
S=(F(-4,3),F(-3,10),F(2,11),F(4,9),F(13,6))
for s,t,b in product(S,S,[F(3,7),F(-11,36)]):
    if s==t:continue
    inv_checks(s,t,b)
    cases+=1
assert cases==40
print("40 actual weighted inverse two-donor calibration controls with both weight signs.")
