"""Exact rational replay of geometric shared-clock nonnegative RK fixtures."""
from fractions import Fraction as F
from math import prod
def trees(p):
    t=[()]; n=[1]
    def forest(remaining,lo):
        if not remaining:yield ();return
        for j in range(lo,len(t)):
            if n[j]>remaining:break
            for x in forest(remaining-n[j],j):yield (j,)+x
    for k in range(2,p+1):
        new=list(forest(k-1,0)); t.extend(new); n.extend([k]*len(new))
    return t,n
def weights(r, exponents, target):
    xs=[r**j for j in exponents]
    m=len(xs)
    A=[[x**j for x in xs]+[z] for j,z in enumerate(target)]
    for j in range(m):
        i=next(i for i in range(j,m) if A[i][j]); A[i],A[j]=A[j],A[i]
        d=A[j][j]; A[j]=[x/d for x in A[j]]
        for i in range(m):
            if i==j:continue
            d=A[i][j]; A[i]=[x-d*y for x,y in zip(A[i],A[j])]
    w=[r[-1] for r in A]
    assert all(x>0 for x in w)
    assert all(sum(v*x**j for v,x in zip(w,xs))==z for j,z in enumerate(target))
    return w
def fixture(p,q,N,lam,S,B,dense):
    eps=F(1,10**(p+2))
    W0=weights(q,S,[F(1,i+1) for i in range(p-1)])
    W1=weights(q,S,[F(1,i+1)-lam for i in range(p-1)])
    Wout=weights(q,B,[F(1,i+1)+(eps if i==p else 0) for i in range(p+1)])
    if dense:
        budget={k:p-(k+N-1)//N for k in range(1,(p-1)*N+1)}
    else:
        ls=set(B); budget={}
        for g in range(p-1,0,-1):
            for k in ls:budget.setdefault(k,g)
            ls={k+j for k in ls for j in S}
    gamma=lam*q**max(budget)
    nums={-1:0}
    A=[{0:gamma}]; c=[gamma]
    for k in sorted(budget,reverse=True):
        x=q**k; th=gamma/(lam*x)
        assert 0<=th<=1
        i=len(A); row={i:gamma}
        for j,w,u in zip(S,W0,W1):
            if k+j in nums:
                v=nums[k+j]; assert budget[k+j]>=budget[k]-1
            else:
                assert budget[k]==1
                v=0
            row[v]=row.get(v,0)+x*((1-th)*w+th*u)
        assert sum(row.values())==x
        nums[k]=i; A.append(row); c.append(x)
    b={nums[k]:v for k,v in zip(B,Wout)}
    assert all(j<=i and z>=0 for i,row in enumerate(A) for j,z in row.items())
    assert all(v>=0 for v in b.values())
    assert all(row[i]==gamma for i,row in enumerate(A))
    T,n=trees(p); U=[]; tf=[]; cnt_p=0
    # For speed evaluate lower-order columns on all rows where they are needed,
    # and top-order columns only at weighted rows. Verify high-grade profiles too.
    stage_grades={nums[k]:g for k,g in budget.items()}
    stage_grades[0]=0
    for i,t in enumerate(T):
        tf.append(n[i]*prod(tf[j] for j in t))
        if n[i]==p:
            f={k:prod(U[u][k] for u in t) for k in b}
        else:
            f={k:prod(U[u][k] for u in t) if g>=n[i]-1 else 0
                for k,g in stage_grades.items()}
        assert sum(z*f[k] for k,z in b.items())==F(1,tf[i])
        for k,y in f.items():
            if stage_grades[k]>=n[i]-1:
                assert y==F(n[i],tf[i])*c[k]**(n[i]-1)
                cnt_p+=1
        if n[i]<p:
            U.append([sum(z*f[v] for v,z in row.items()) if stage_grades[k]>=n[i] else 0
                      for k,row in enumerate(A)])
        else:U.append([])
    assert sum(z*c[k]**p for k,z in b.items())==F(1,p+1)+eps
    return len(A),len(T),cnt_p,gamma
if __name__=='__main__':
    spec=[
        (5,F(9,10),21,F(1,200),[2,3,14,15],[1,2,6,7,20,21]),
        (6,F(23,25),37,F(1,288),[1,6,7,24,25],[1,5,6,15,16,36,37]),
        (7,F(47,50),44,F(1,392),[1,2,11,12,35,36],[1,2,6,7,18,19,43,44]),
        (8,F(19,20),63,F(1,512),[1,6,7,19,20,49,50],[1,5,6,14,15,30,31,62,63]),
        (9,F(24,25),76,F(1,648),[1,2,9,10,27,28,65,66],[1,2,6,7,17,18,36,37,75,76]),
    ]
    for p,*a in spec:
        for dense in (True,False):
            n,m,w,g=fixture(p,*a,dense)
            print(f"p={p} {'full' if dense else 'pruned'}: {n} stages, {m} exact raw weights, {w} checked profile entries, γ≈{float(g):.5g}.",flush=True)
