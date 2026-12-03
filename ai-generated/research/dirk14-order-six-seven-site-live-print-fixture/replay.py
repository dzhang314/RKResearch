from pathlib import Path
from functools import lru_cache
from runpy import run_path
from math import prod
from flint import fmpq, fmpq_mat

from hashlib import sha256
here=Path(__file__).resolve().parents[1]
p=here/"dirk14-degree-seven-half-trapezoid-old"/"replay.py"
assert sha256(p.read_bytes()).hexdigest()=="3aa73a7af444201adb1c3720134ba4af8f7b8825007df71e29804f6d15b7cd5f"
T=run_path(str(p))
Q=fmpq; Z,O=Q(0),Q(1)
dot=lambda x,y:sum((a*b for a,b in zip(x,y,strict=True)),start=Z)
def mat(x,n):return fmpq_mat([[y**j for y in x]for j in range(n)])
def ss(A,b):
    xx=A.solve(fmpq_mat([[x]for x in b]))
    return [xx[j,0]for j in range(xx.nrows())]
def det(A):return fmpq_mat(A).det()
def lprod(v):return prod(v,start=O)
def B0(c,w):
    Y=[O-x for x in c]
    p=lambda x:16-120*x+240*x*x-140*x**3
    hp=[Z]+[p(x)for x in c[1:]]
    mu=c[1]**3/(6*hp[1]); h=[mu*x for x in hp]
    bary=[O/(w0*lprod(x-q for q in c if q!=x))for w0,x in zip(w,c,strict=True)]
    k=[a*x*(1-x)for a,x in zip(bary,c,strict=True)]
    ka=Y[5]**3/(6*k[5]); k=[ka*x for x in k]
    tgt=lambda x,h,i,j:w[i]*(x[i]**(j+1)/(j+1)+(h[i]if j==2 else Z))
    B=[[Z]*7 for _ in range(7)]
    for i in range(4):
        n=min(i+1,3)
        B[i][:n]=ss(mat(c[:n],n),[tgt(c,h,i,j)for j in range(n)])
    for j in range(7):
        I=list(range(max(4,j),7))
        rhs=[tgt(Y,k,j,l)-sum((B[i][j]*Y[i]**l for i in range(4)),start=Z)for l in range(len(I))]
        for i,z in zip(I,ss(mat([Y[i]for i in I],len(I)),rhs),strict=True):
            B[i][j]=z
    for j in range(3):
        for i in range(7):
            assert dot(B[i],[x**j for x in c])==tgt(c,h,i,j)
            assert dot([L[i]for L in B],[x**j for x in Y])==tgt(Y,k,i,j)
    A=[[q/w[i]for q in L]for i,L in enumerate(B)]
    assert all(not any(L[i+1:])for i,L in enumerate(A))
    assert all(sum(L,start=Z)==x for L,x in zip(A,c,strict=True))
    return A,c,w,h

c=[Q(i,14)for i in (0,3,4,8,10,13,14)]
c[3]+=Q(1,1000)
assert all(y>x for x,y in zip(c,c[1:]))
w=[Q(1,16)]+ss(mat(c[1:],6),[O/(j+1)-(Q(1,16)if j==0 else Z)for j in range(6)])
assert all(w)
err=dot(w,[x**6 for x in c])-O/7
assert err==-Q(41,54880000)
A,c,w,h=B0(c,w)
A8=[L+[Z]for L in A]+[w+[Z]]
C=c+[O]
BW=w+[Z]
@lru_cache(None)
def phi(t):
    if not t:return [O]*8
    return [prod(L,start=O)for L in zip(*([dot(r,phi(s))for r in A8]for s in t),strict=True)]
F=[]
n=0
for k in range(1,9):
    for t in T["trees"](k):
        z=phi(t)
        rho=[a-Q(k,T["den"](t))*x**(k-1)for a,x in zip(z,C,strict=True)]
        if k<=6:
            F.append(rho)
            assert dot(BW,z)==Q(1,T["den"](t))
            n+=1
        if k<=7:assert rho[-1]==0
assert n==37 and fmpq_mat(F).rref()[1]==5
assert phi(((),)*6)[-1]==O
assert phi((((),)*6,))[-1]-O/7==err
print("Seven-row literal rational order-six output: all 37 original checks, strict order-seven corolla failure, exact F6 rank five.")
print("Its eighth old output row is individually pure through seven, with a live original size-eight sixth primitive.")
