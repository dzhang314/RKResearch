"""Greedy chronological row-basis compression over Q and prime fields."""
from fractions import Fraction
from pathlib import Path
from runpy import run_path
from contextlib import redirect_stdout
from io import StringIO
from random import Random
from math import prod
with redirect_stdout(StringIO()):
    trees=run_path(str(Path(__file__).resolve().parent.parent /
                     "rk-tree-stump-finite-algebra-lift/replay.py"))["trees"]

def run(q):
    def F(v):
        return Fraction(v) if q==0 else int(v)%q
    def inv(v):
        return 1/v if q==0 else pow(v,-1,q)
    def mul(A,B):
        return [[F(sum(x*y for x,y in zip(row,col))) for col in zip(*B)] for row in A]
    def weights(A,T):
        w={}
        for t in T:
            fac=[[F(sum(a*z for a,z in zip(row,w[u]))) for row in A] for u in t]
            w[t]=[F(prod(f[i] for f in fac)) for i in range(len(A))]
        return [list(row) for row in zip(*[w[t] for t in T])]
    def basis(R):
        keep=[]; piv=[]; echelon=[]; transform=[]; representations=[]
        for i,row in enumerate(R):
            v=list(row)
            c=[F(0)]*len(keep)
            for j,e in enumerate(echelon):
                scale=v[piv[j]]
                v=[F(a-scale*b) for a,b in zip(v,e)]
                c=[F(a+scale*b) for a,b in zip(c,transform[j])]
            if any(v):
                j=next(j for j,a in enumerate(v) if a)
                scale=inv(v[j])
                keep.append(i); piv.append(j)
                echelon.append([F(a*scale) for a in v])
                transform=[r+[F(0)] for r in transform]
                transform.append([F(-scale*a) for a in c]+[F(scale)])
                representations=[r+[F(0)] for r in representations]
                c=[F(0)]*(len(keep)-1)+[F(1)]
            representations.append(c)
        return keep,representations

    checks=cases=removed=0
    for s in (3,5,8,12):
        for p in range(1,7):
            T,_=trees(p)
            for form in ("explicit","common","mixed"):
                for seed in range(3):
                    rng=Random(1000*s+100*p+seed)
                    A=[[F(rng.randrange(-5,6)) if j<i else F(0) for j in range(s)] for i in range(s)]
                    for i in range(s):
                        A[i][i]=F(0 if form=="explicit" else 1 if form=="common" else rng.randrange(-2,3))
                    R=weights(A,T)
                    keep,P=basis(R)
                    B=mul([A[i] for i in keep],P)
                    V=weights(B,T)
                    assert all(B[i][j]==0 for i in range(len(B)) for j in range(i+1,len(B)))
                    assert all(B[i][i]==A[j][j] for i,j in enumerate(keep))
                    assert V==[R[i] for i in keep]
                    assert mul(P,V)==R
                    assert len(basis(V)[0])==len(V)
                    checks+=(s+len(B))*len(T)
                    cases+=1; removed+=s-len(B)
    print(f"field={'Q' if q==0 else 'F'+str(q)}, tableaux={cases}, deleted stages={removed}, coordinate checks={checks}")
for q in (0,2,3,5):
    run(q)
