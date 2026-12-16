#!/usr/bin/env python3
# Pure Python exact arithmetic; no repository or SymPy inputs.
from fractions import Fraction as Q

p = 101
def trim(poly):
    a = [x % p for x in poly]
    while a and not a[-1]:
        a.pop()
    return a
def add(a, b):
    c = [0] * max(len(a), len(b))
    for i, x in enumerate(a): c[i] += x
    for i, x in enumerate(b): c[i] += x
    return trim(c)
def scale(a,t):
    return trim([x*t for x in a])
def mul(a, b):
    if not a or not b: return []
    c = [0] * (len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): c[i+j] += x*y
    return trim(c)
def rem(a,b):
    a = trim(a)
    while len(a) >= len(b) and a:
        c = a[-1] * pow(b[-1], -1, p)
        a = add(a,[0]*(len(a)-len(b))+scale(b,-c))
    return a
def gcd(a,b):
    a,b = trim(a),trim(b)
    while b: a,b = b,rem(a,b)
    return scale(a,pow(a[-1],-1,p)) if a else []
def sylvester(f,g):
    n=len(f)-1; m=len(g)-1
    rows = ([[0]*i+f[::-1]+[0]*(m-1-i) for i in range(m)]
          + [[0]*i+g[::-1]+[0]*(n-1-i) for i in range(n)])
    sig=1
    for j in range(n+m):
        pivot=next((k for k in range(j,n+m) if rows[k][j]%p),None)
        if pivot is None: return 0
        if pivot!=j: rows[pivot],rows[j]=rows[j],rows[pivot]; sig=-sig
        a=rows[j][j]%p
        sig=sig*a%p
        for k in range(j+1,n+m):
            l=rows[k][j]*pow(a,-1,p)%p
            for i in range(j,n+m): rows[k][i]=(rows[k][i]-l*rows[j][i])%p
    return sig%p

def interpolate(values):
    # Universal (already padded) Sylvester determinant in t has degree <=49.
    a = []
    f = [1]  # binomial(t,0)
    vals=list(values)
    while vals:
        a=add(a,scale(f,vals[0]))
        k=len(values)-len(vals)
        vals=[(y-x)%p for x,y in zip(vals,vals[1:])]
        f=scale(mul(f,[-k,1]),pow(k+1,-1,p))
    return a

def pqmul(a,b):
    c=[Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]+=x*y
    return c
def iq(a): return [Q(0)]+[c/Q(i+1) for i,c in enumerate(a)]
def pqadd(a,b):
    c=[Q(0)]*max(len(a),len(b))
    for i,x in enumerate(a): c[i]+=x
    for i,x in enumerate(b): c[i]+=x
    while c and not c[-1]: c.pop()
    return c
def pqscale(a,t): return [Q(t)*x for x in a]

H1=[Q(-4,35),Q(6,7),Q(-12,7),Q(1)]
H2=[Q(3,10),Q(-6,5),Q(1)]
for j in range(3):
    assert sum(c/Q(i+j+2) for i,c in enumerate(H1))==0
for j in range(2):
    assert sum(c/Q(i+j+2) for i,c in enumerate(H2))==0
R1=pqmul([0,-1,1],H1); R2=pqmul([0,-1,1],H2)
V1=iq(R1); V2=iq(R2); W1=iq([0]+R1); W2=iq([0]+R2)
assert V1==pqscale(pqmul([0,0,1,-2,1],pqmul([-2,5],[-6,7])),Q(1,210))
assert W1==pqscale(pqmul([0,0,0,1,-2,1],[8,-35,30]),Q(1,210))
P=[210,-672,819,-460,100]
det=pqadd(pqmul(V1,W2),pqscale(pqmul(W1,V2),-1))
want=pqscale(pqmul([0,0,0,0,0,0,1,-2,1],P),Q(-1,126000))
assert det==want

# Denominators and leading coefficients used in all reductions are units.
assert all(x%p for x in [2,5,7,8,20,35,56,210,600,126000,429,P[-1]])
assert sum(P)%p and P[0]%p  # in particular t-1 and t do not divide the quartic
D=[1,-27,225,-825,1485,-1287,429]
F=mul(D,[-1,1])
values=[sylvester(F,[c*pow(t,i,p)%p for i,c in enumerate(F)]) for t in range(50)]
res=interpolate(values)
assert len(res)==50
rr=rem(res,trim(P))
assert gcd(res,P)==[1]
for q in [2*pow(5,-1,p)%p,6*pow(7,-1,p)%p]:
    assert gcd(D,[c*pow(q,i,p)%p for i,c in enumerate(D)])==[1]
print("det verified; full Sylvester degree", len(res)-1, "remainder mod P:", rr)
print("gcd(P, full Sylvester), gcd(D,D(2x/5)), gcd(D,D(6x/7)) all one mod 101")
