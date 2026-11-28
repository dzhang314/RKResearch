#!/usr/bin/env python3
"""Three genuine Boole copies replacing the old Jacobi-injected 19-stage opening."""
from pathlib import Path
from fractions import Fraction as Q
from functools import cache
from itertools import combinations_with_replacement,product
from math import lcm,gcd,factorial,prod
import json,sys
D=Path(__file__).resolve().parent
old=json.loads((D.parent/'dirk12-eighteen-factorial-boole'/'boole-target-old.json').read_text()); rev=json.loads((D/'reverse-fit17.json').read_text())
def dot(a,b):return sum(x*y for x,y in zip(a,b,strict=True))
def lin(A,v):return [dot(a,v) for a in A]
def weights(F):return [Q(x) for x in F]
def Bmat(M):return [weights(r) for r in M]
def ev(f,x):return sum(a*x**i for i,a in enumerate(f))
def poly(xs):
    p=[Q(1)]
    for x in xs:p=[a-x*b for a,b in zip([0]+p,p+[0],strict=True)]
    return p
def unit_den(D):
    while (g:=gcd(D,factorial(12)))>1:D//=g
    return D==1

s=Q(1,3)
A=[[s*q for q in row] for row in Bmat(old['A'])]
c=[s*q for q in weights(old['c'])]
Dmap=[[q/s**j for q in row] for j,row in enumerate(Bmat(old['decoder']))]
assert len(c)==len(A)==9 and len(Dmap)==6
assert c==list(map(Q,('0','1/12','1/6','1/4','1/3','1/3','-1/3','1/2','2/3')))
assert lin(A,[Q(1)]*9)==c and lin(A,c)==[x**2/2 for x in c]
assert all(lin(Dmap,[x**j for x in c])==[int(i==j) for i in range(6)] for j in range(6))
copy=(5,7,8); r,z,u=(c[j] for j in copy)
assert (r,z,u)==tuple(map(Q,('1/3','1/2','2/3')))
for i in (0,*copy):
    assert [sum(row[j]*c[i]**k for k,row in enumerate(Dmap)) for j in range(9)]==[int(i==j) for j in range(9)]
for i in copy:
    assert A[i]==[sum(row[j]*c[i]**(k+1)/(k+1) for k,row in enumerate(Dmap)) for j in range(9)]

def parts(n,l=1):
    if not n:yield ();return
    for j in range(l,n+1):
        for p in parts(n-j,j):yield (j,*p)
F={1:[()]}
@cache
def tree(t):
    U=[tree(v) for v in t]; n=1+sum(q[0] for q in U);f=n*prod(q[1] for q in U)
    W=[lin(A,g) for i,j,g in U];V=[prod(row[i] for row in W) for i in range(9)]
    return n,f,V
for n in range(2,8):
    F[n]=[]
    for p in parts(n-1):
        C=[combinations_with_replacement(F[j],p.count(j)) for j in sorted(set(p))]
        for x in product(*C):F[n].append(tuple(v for u0 in x for v in u0))
assert [len(F[i]) for i in range(1,8)]==[1,1,2,4,9,20,48]
B=[]
for n,T in F.items():
    for t in T:
        k,N,V=tree(t); assert k==n
        f=Q(n,N); q=lin(Dmap,V)
        assert all(V[j]==f*c[j]**(n-1) for j in (0,*copy))
        if n<=6:assert q==[f if i==n-1 else 0 for i in range(6)]
        else:
            g=q+[-f]
            assert all(not ev(g,c[j]) for j in (0,*copy))
            B.append(g)
basis={}
for profile in B:
    v=profile[:]
    for j,pivot in sorted(basis.items()):
        if v[j]:v=[x-v[j]*y for x,y in zip(v,pivot,strict=True)]
    q=next((j for j,x in enumerate(v) if x),None)
    if q is not None:basis[q]=[x/v[q] for x in v]
assert len(B)==48 and len(basis)==3
print('All 48 size-seven rooted profiles span the three-dimensional copy band',flush=True)
print('True Boole/Jacobi-free old decoder: all 85 actual rooted vectors and exact 3 copy rows pass',flush=True)

x=weights(rev['x']); w=weights(rev['w']); w0=Q(rev['w0']); K=Bmat(rev['K']); dl=weights(rev['delta']); y=[1-q for q in x]
n=len(x); assert x[-3:]==[u,z,r] and n==11
assert all(not a for i,row in enumerate(K) for j,a in enumerate(row) if j>i)
W=[[score*t**j for score,t in zip(w,y,strict=True)] for j in range(6)]
G=[a/6+b for a,b in zip(W[3],dl,strict=True)]
assert G==weights(rev['G'])
assert all(sum(score*t**j for score,t in zip(w,x,strict=True))+(w0 if j==0 else 0)==Q(1,j+1) for j in range(12))
py=[W[1],[v/2 for v in W[2]],[a/2+b for a,b in zip(W[3],dl,strict=True)],[(a+3*t*b)/2 for a,t,b in zip(W[4],y,dl,strict=True)]]
assert all(lin(K,p)==q for p,q in zip(W,py,strict=False))
assert lin(K,dl)==[b*t/4 for b,t in zip(dl,y,strict=True)]
assert all(not sum(a*t**j for a,t in zip(G,x,strict=True)) for j in range(1,9))
assert all(lin(K,G)[i]==y[i]*G[i]/2 for i in range(n))
KW4=lin(K,W[4]); KXG=lin(K,[a*b for a,b in zip(x,G,strict=True)])
for f in B:
    v=[ev(f,z0) for z0 in x]
    assert dot(v,KW4)==dot(v,W[5])/5 and not dot(v,KXG)
print('new literal rational reverse fit satisfies every actual Boole size-seven top cut',flush=True)

xf=x[::-1]; Kf=[[K[n-1-j][n-1-i] if j<=i else Q(0) for j in range(n)] for i in range(n)]
E=[[t**j for j in range(6)] for t in xf]; J=[[t**(j+1)/(j+1) for j in range(6)] for t in xf]
ED=zip(*E,strict=True); EJ=[[J[i][j]-dot(Kf[i],p) for i in range(n)] for j,p in enumerate(ED)]
new=[r+[Q(0)]*n for r in A]
for i,row in enumerate(zip(*EJ,strict=True)):
    new.append([sum(v*r[j] for v,r in zip(row,Dmap,strict=True)) for j in range(9)]+Kf[i])
cn=c+xf; s=[w0]+[Q(0)]*8+w[::-1]
assert lin(new,[Q(1)]*(9+n))==cn
for j,k in enumerate(copy):
    v=[Q(0)]*(9+n)
    for i in range(j+1):v[9+i]+=Kf[j][i];v[copy[i]]-=Kf[j][i]
    assert new[9+j]==[p+q for p,q in zip(new[k],v,strict=True)]
for i,k in enumerate(copy):
    for row in new:row[k]+=row[9+i]
    s[k]+=s[9+i]
keep=[i for i in range(9+n) if i not in (9,10,11)];assert len(keep)==17
A=[[new[i][j] for j in keep] for i in keep]; c=[cn[i] for i in keep]; b=[s[i] for i in keep]
assert not any(a for i,r in enumerate(A) for j,a in enumerate(r) if j>i)
assert A[0][0]==0 and A[1][1]==Q(1,24) and lin(A,[Q(1)]*17)==c
D0=lcm(*(z.denominator for r in A for z in r),*(z.denominator for z in b));assert D0>0
e=next((j for j in range(1,30) if factorial(12)**j%D0==0),None)
B=13*dot(b,[q**12 for q in c])-1
U=[Q(1)]*17
for _ in range(12):U=lin(A,U)
T=factorial(13)*dot(b,U)-1
M=130*dot(b,[q*q*z for q,z in zip(c,lin(A,[q**9 for q in c]),strict=True)])-1
N=gcd(B.numerator,T.numerator,M.numerator)
print('three exact copies at indices',copy,'scaled sites',(r,z,u),'literal physical width',len(A),'D',D0,'minimum factorial exponent',e,flush=True)
print('scaled next bush,tall,mixed',B,T,M,'numerator gcd',N,flush=True)
O=dict(order=12,stages=17,A=[list(map(str,row)) for row in A],b=list(map(str,b)),c=list(map(str,c)),common_denominator=D0,smallest_factorial_exponent=e,scaled_next_bush=str(B),scaled_next_tall=str(T),scaled_next_mixed=str(M),next_num_gcd=N)
Path(sys.argv[1] if len(sys.argv)>1 else 'tableau17-rebuilt.json').write_text(json.dumps(O,separators=(',',':'))+'\n')
