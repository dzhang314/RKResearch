"""Exact Jacobi coefficient/Bezout replay over the rationals, no dependencies."""
from fractions import Fraction as F

D=[1,-27,225,-825,1485,-1287,429]

def trim(a):
    a=list(a)
    while a and a[-1]==0:
        a.pop()
    return a

def axpy(a,b,c):
    r=[F(0)]*max(len(a),len(b))
    for i,x in enumerate(a): r[i]+=x
    for i,x in enumerate(b): r[i]+=c*x
    return trim(r)

def inner(a,b):
    return sum(F(x*y,(i+j+2)*(i+j+3)) for i,x in enumerate(a) for j,y in enumerate(b))

def rem(a,b):
    while len(a)>=len(b):
        c=a[-1]/b[-1]
        a=axpy(a,[F(0)]*(len(a)-len(b))+b,-c)
    return a

def gcd(a,b):
    while b:
        a,b=b,rem(a,b)
    return [v/a[-1] for v in a]

J=[]
for n in range(7):
    x=[F(0)]*n+[F(1)]
    a=x
    for q in J:
        a=axpy(a,q,-inner(x,q)/inner(q,q))
    assert a[-1]==1 and all(inner(a,[F(0)]*m+[1])==0 for m in range(n))
    J.append(a)
assert J[6]==[F(a,429) for a in D]
assert [F(0)]+J[4]==axpy(axpy(J[5],J[4],F(1,2)),J[3],F(2,33))
assert [F(0)]+J[5]==axpy(axpy(J[6],J[5],F(1,2)),J[4],F(35,572))
assert gcd(J[6],J[5])==[F(1)]
assert gcd(J[6],[i*x for i,x in enumerate(J[6]) if i])==[F(1)]
print("exact rational Jacobi Gram, both multiplication recurrences and two derivative/adjacent gcds: OK")
