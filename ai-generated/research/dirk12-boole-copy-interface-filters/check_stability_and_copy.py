"""Stability degree of the literal uniform18, and the last decoder column."""
from fractions import Fraction as Q
from pathlib import Path
from sys import argv
import json

def mul(a,b):
    c=[Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    return c

def eva(a,x):
    v=0
    for y in a[::-1]:v=v*x+y
    return v

def mod(a,p):
    return a.numerator*pow(a.denominator,-1,p)%p

def determinant(M,p):
    a=[list(row)for row in M]; n=len(a); out=1
    for i in range(n):
        k=next((k for k in range(i,n) if a[k][i]%p),None)
        if k is None:return 0
        if k!=i:a[i],a[k]=a[k],a[i];out=-out
        d=a[i][i]%p;out=out*d%p;iv=pow(d,-1,p)
        for k in range(i+1,n):
            if a[k][i]:
                h=a[k][i]*iv%p
                a[k]=[(x-h*y)%p for x,y in zip(a[k],a[i],strict=True)]
    return out%p

def gdegree(a,b,p):
    a=a[:]; b=b[:]
    while b:
        iv=pow(b[-1],-1,p)
        while len(a)>=len(b):
            v=a[-1]*iv%p;i=len(a)-len(b)
            for j,r in enumerate(b):a[i+j]=(a[i+j]-v*r)%p
            while a and not a[-1]:a.pop()
        a,b=b,a
    return len(a)-1

base=Path(argv[1]) if len(argv)>1 else Path(__file__).resolve().parent.with_name('dirk12-eighteen-factorial-boole')
J=json.loads((base/'tableau18.json').read_text()); A=[list(map(Q,row))for row in J['A']]; B=list(map(Q,J['b']));n=len(A)
assert n==18 and len(B)==n and all(not any(row[i+1:]) for i,row in enumerate(A))
Qp=[Q(1)]
for i in range(n):
    if A[i][i]:Qp=mul(Qp,[Q(1),-A[i][i]])
assert len(Qp)==15
v=[Q(1)]*n; series=[Q(1)]
for j in range(n):
    series.append(sum(x*y for x,y in zip(B,v,strict=True)))
    v=[sum(x*y for x,y in zip(row,v,strict=True))for row in A]
Pp=mul(series,Qp)[:n+1]; assert Pp[-1]
p=41
pm,qm=[[mod(x,p) for x in pol]for pol in (Pp,Qp)]
assert pm==[1,4,36,20,8,1,25,29,17,29,32,21,16,12,31,38,35,34,32]
assert qm==[1,3,12,20,31,18,32,7,22,24,24,11,19,1,39]
assert gdegree(pm,qm,p)==0
am=[[mod(x,p) for x in row] for row in A];bm=[mod(x,p)for x in B]
for z in range(n+1):
    U=[[(int(i==j)-z*am[i][j])%p for j in range(n)]for i in range(n)]
    V=[[(int(i==j)+z*(bm[j]-am[i][j]))%p for j in range(n)]for i in range(n)]
    assert determinant(U,p)==eva(qm,z)%p
    assert determinant(V,p)==eva(pm,z)%p
print('stability degrees numerator, denominator:',len(Pp)-1,len(Qp)-1)
print('modulo 41:',pm,qm,'gcd degree 0; all 38 determinant checks agree')

raw=json.loads((base/'boole-target-old.json').read_text())
a,b,c=map(Q,('1/3','1/2','2/3'))
F=mul(mul([0,0,1],[a*a,-2*a,1]),[b*b,-2*b,1])
dF=[(i+1)*q for i,q in enumerate(F[1:])]
h=eva(dF,c); assert h==Q(7,243)
pred=[q/h for q in dF]
actual=[3**i*Q(row[-1])for i,row in enumerate(raw['decoder'])]
assert pred==actual
print("last scaled decoder column, ascending:",tuple(map(str,pred)))
print("primitive derivative at the third clock:",h)
print("quadratic third-copy unit factor:",3*c*c-2*(a+b)*c+a*b)
