"""Exact seventh-grade release from a new virtual B6 / L5 head."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'erk12-beta-virtual-five-first-dead'))
from head import H, Q, basis, catalog, size, solve, tree
import sympy as s

X=s.Symbol('X')
C=lambda v:H.convert(Q(v))
T=catalog(7);T4=[t for t in T if size(t)<=4];T5=[t for t in T if size(t)<=5];T6=[t for t in T if size(t)<=6]
JO=5
rows=('','1/3','0 2/3','1/12 1/3 -1/12',
      '-1/16 9/8 -3/16 -3/8','0 9/8 -3/8 -3/4 1/2','9/44 -9/11 63/44 18/11 0 -16/11')
weights='11/120 0 27/40 27/40 -4/15 -4/15 11/120'
def rnk(M):
    return len(basis(M,[H.zero]*len(M),H))
def eq(A,v):
    return sum(u*w for u,w in zip(A,v,strict=True))
def pad(a,n):return a+[H.zero]*(n-len(a))
def recip(t):return C(Q(1,size(t)))
def rankpairs(A,L):
    F=tree(A,L,H)
    M=list(F.values())
    d=max(map(size,L))
    N=[[C(size(t)==j+1) for j in range(d)]for t in L]
    return rnk(M),rnk([a+b for a,b in zip(M,N,strict=True)])

def build():
    A=[list(map(C,r.split()))for r in rows]
    B=list(map(C,weights.split()))
    FF=tree(A,T,H)
    assert len(T6)==37
    assert all(eq(B,FF[t])==recip(t)for t in T6)
    assert next(t for t in T if size(t)==7 and eq(B,FF[t])!=recip(t))
    assert [rankpairs(A,L)[0] for L in (T4,T5,T6)]==[6,7,7]
    fac=s.Matrix([FF[t]for t in T4]).nullspace()
    assert len(fac)==1
    delta=list(map(C,fac[0]))
    A.append([a+b for a,b in zip(pad(A[JO],7),delta,strict=True)])
    FF=tree(A,T,H)
    assert all(FF[t][JO]==FF[t][7] for t in T5)
    piv=[t for t in T6 if FF[t][JO]!=FF[t][7]]
    assert piv and all(size(t)==6 for t in piv)
    assert [rankpairs(A,L)[0] for L in (T4,T5,T6)]==[6,7,8]
    B=pad(B,8)
    L=list(B);L[7]+=H.one;L[JO]-=H.one
    assert all(eq(B,FF[t])==recip(t)for t in T6)
    assert all(eq(L,FF[t])==recip(t)for t in T5)
    assert all(eq(L,FF[t])!=recip(t)for t in piv)
    for t in (0,-1):
        A.append(pad([v+t*(u-v) for u,v in zip(B,L,strict=True)],len(A)))
    F0=tree(A,T,H)
    assert all(x==H.one for t in T6 for x in F0[t][8:])
    flat=lambda t:len(t)==1 and size(t[0])==6
    assert any(len(set(F0[t][8:]))==2 for t in T if flat(t))
    r5,a5=rankpairs(A,T5)
    assert (r5,a5)==(8,9)
    M=[F0[t] for t in T5]
    N=s.Matrix(M).T.nullspace()
    forms=[s.Poly(sum(v[j]*X**(size(t)-1)for j,t in enumerate(T5)),X)
           for v in N]
    nonzero=[f.monic()for f in forms if f]
    assert len(set(nonzero))==1
    g=nonzero[0]
    I=s.Poly(s.integrate(g.as_expr(),(X,0,X)),X)
    print('raw 7,8,10 stage rank pairs for k=4,5,6,7:',
      [[rankpairs(A[:d],L)for L in (T4,T5,T6,T)]for d in (7,8,10)],flush=True)
    print('actual remaining polynomial alias:',g.as_expr(),'; primitive:',s.factor(I.as_expr()),flush=True)
    C1=s.Poly(X**2*(X-1)**2,X)
    q,r=s.div(I,C1);assert not r and q.degree()==1
    x=-q.nth(0)/q.nth(1)
    assert x not in (Q(0),Q(1)) and g.eval(x)
    a=solve(M,[C(x**size(t)/size(t))for t in T5],H)
    # Use the genuine grade-six donor rather than the default earlier free section.
    a[7]+=H.one
    a[JO]-=H.one
    assert a[7]
    assert all(eq(a,F0[t])==C(x**size(t)/size(t))for t in T5)
    A.append(a)
    assert rankpairs(A,T5)==(9,9)
    assert all(tree(A,T6,H)[t][-1]==C(x**(size(t)-1))for t in T6)
    dif=[(t,eq(a,F0[t])-C(x**size(t)/size(t)))for t in T6 if eq(a,F0[t])!=C(x**size(t)/size(t))]
    assert dif and all(size(t)==6 for t,h in dif)
    print('Exact virtual-mesh midpoint x:',x,', nonzero actual tap to clone:',a[7],', first grade-six primitive defect:',dif[0][1],flush=True)
    return A,L,B,x,delta,dif

if __name__=='__main__':build()
