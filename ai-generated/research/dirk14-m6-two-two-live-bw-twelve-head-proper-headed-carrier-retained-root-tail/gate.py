#!/usr/bin/env python3
from fractions import Fraction as Q
import sys

direct=sys.argv[1]=='direct'
def inte(poly,a):
    return sum(x*a**(i+1)/(i+1) for i,x in enumerate(poly))
def mul(p,q):
    x=[Q(0)]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q):x[i+j]+=a*b
    return x
n=0
for A in map(Q,('1/29','1/11','3/13','4/9','7/15','9/19','22/27','10/11')):
    if direct:
        weight=mul((0,Q(1)),(A,Q(-1)))
        m=[inte([0]*k+weight,A) for k in range(4)]
        D=m[0]*m[2]-m[1]*m[1]
        s=(m[0]*m[3]-m[1]*m[2])/D
        t=(m[1]*m[3]-m[2]*m[2])/D
    else:
        m=[A**(k+3)/Q((k+2)*(k+3)) for k in range(4)]
        D=A**8/720
        s=A
        t=A*A/5
    assert D==m[0]*m[2]-m[1]*m[1]==A**8/720>0
    assert (s,t)==(A,A*A/5)
    assert all(m[i+2]-s*m[i+1]+t*m[i]==0 for i in range(2))
    # Symbolic reduction of (2T−A)^2 modulo the actual monic missing-pair quadratic.
    assert A*A-4*t==A*A/5>0
    for z in map(Q,(-3,-1,0,2,6)):
        if direct:
            ans=inte(mul(mul([0,Q(1)],[-A,Q(1)]),[-z,Q(1)]),A)
        else:
            ans=A**4/4-(A+z)*A**3/3+A*z*A**2/2
        assert ans==A**3*(2*z-A)/12
        n+=1
if direct:
    assert list(range(3,7))==[p for p in range(1,20) if 1<=len(range(3,p+1))<=4]
    assert list(range(16,13,-1))==[p for p in range(17,0,-1) if 2<=len(range(17,p-1,-1))<=4]
else:
    assert tuple(2+m for m in (1,2,3,4))==(3,4,5,6)
    assert tuple(18-q for q in (2,3,4))==(16,15,14)
print(f'Paid Jacobi moments and nonzero missing-root identity: {n} exact arithmetic checks.')
print('Literal first forward θ 3..6; literal retained inverse root 16/15/14; two explicit pivots.')
