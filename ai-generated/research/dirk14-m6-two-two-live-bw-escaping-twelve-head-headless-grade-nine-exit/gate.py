#!/usr/bin/env python3
"""Exact degree and guard controls for the actual grade-nine polynomial gate."""
from fractions import Fraction as F
import sys
assert sys.argv[1:] in ([],["fast"],["direct"])
direct=sys.argv[1:]==["direct"]

def norm(a):
    a=list(map(F,a))
    while a and a[-1]==0: a.pop()
    return a
def scale(a,c): return norm(c*x for x in a)
def add(a,b):
    return norm((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0)
                for i in range(max(len(a),len(b))))
def sub(a,b): return add(a,scale(b,-1))
def mul(a,b):
    x=[F(0)]*max(0,len(a)+len(b)-1)
    for i,c in enumerate(a):
        for j,d in enumerate(b): x[i+j]+=c*d
    return norm(x)
def rem(a,b):
    a=norm(a)
    while a and len(a)>=len(b):
        a=sub(a,[F(0)]*(len(a)-len(b))+scale(b,a[-1]/b[-1]))
    return a
def gcd(a,b):
    while b: a,b=b,rem(a,b)
    return scale(a,1/a[-1])
def diff(a): return norm(i*a[i] for i in range(1,len(a)))
def at(a,t):
    c=F(0)
    for x in reversed(a): c=c*t+x
    return c
def coeff(a,k): return a[k] if k<len(a) else 0
def solve(A,b):
    m,n=len(A),len(A[0])
    a=[list(map(F,row))+[F(y)] for row,y in zip(A,b)]
    for j in range(n):
        i=next(i for i in range(j,m) if a[i][j])
        a[i],a[j]=a[j],a[i]
        p=a[j][j]
        a[j]=[x/p for x in a[j]]
        for i in range(m):
            if i!=j:
                q=a[i][j]
                a[i]=[x-q*y for x,y in zip(a[i],a[j])]
    if any(x[-1] for x in a[n:]):
        return None
    return [x[-1] for x in a[:n]]

D=norm([1,-27,225,-825,1485,-1287,429])
L=norm([-1,56,-756,4200,-11550,16632,-12012,3432])
G=[F(0)]+D
H=mul([-1,1],G)
if direct:
    IG=[F(0)]+[c/(i+1) for i,c in enumerate(G)]
    T=sub(IG,scale(H,F(1,8)))
else:
    T=scale(mul([0,1],add(L,scale(mul([1,-1],diff(L)),F(1,7)))),F(1,56))
S=rem(mul([-1,1],T),H)
assert len(S)==8 and gcd(D,S)==[1]
assert not rem(sub(S,scale(mul(mul([-1,1],[0,1]),L),F(1,56))),D)
print("Exact fixed S: degree seven, coprime to D, and the direct (r−1)r L7(r)/56 residue.")

f=[F(1)]
for r in [-8,-7,-6,-5,-4]:
    f=mul(f,[-r,1])
assert gcd(f,S)==[1]
nodes=list(map(F,range(-3,9)))
n=0
for th in map(F,[0,1,-2,F(3,2),5,F(-9,4)]):
    for typ in (0,1,2):
        lam=F(7,3)
        g=[lam] if typ==0 else scale([-(th if typ==1 else th+2),1],lam)
        assert gcd(f,g)==[1]
        fg=mul(f,g)
        Sg2=mul(S,mul(g,g))
        p0=mul([-th,1],mul(f,f))
        if direct:
            A=[[at(fg,x)*x**i for i in range(6)]+[-at(Sg2,x)] for x in nodes]
            target=[-at(p0,x) for x in nodes]
        else:
            A=[[coeff(fg,j-i) if j>=i else 0 for i in range(6)]+[-coeff(Sg2,j)]
               for j in range(12)]
            target=[-coeff(p0,j) for j in range(12)]
        sol=solve(A,target)
        if typ==1:
            assert sol==scale(f,-1/lam)+[F(0)]
            assert not add(p0,mul(fg,sol[:6]))
        else:
            assert sol is None
        n+=1
assert n==18
print("18 exact twelve-equation controls: pole must be the actual clock; constant/nonmatching excluded, endpoints and collisions retained.")
