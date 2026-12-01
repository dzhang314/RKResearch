#!/usr/bin/env python3
"""Exact signed, chronological quotient controls; not order-14 source tableaux."""
from fractions import Fraction as Q
from itertools import product
from math import prod
from sys import argv
direct=argv[1]=='direct'
def zero(a,b):return [[Q(0) for _ in range(b)] for _ in range(a)]
def eye(n):return [[Q(i==j) for j in range(n)] for i in range(n)]
def dot(a,b):return sum((x*y for x,y in zip(a,b)),Q(0))
def mv(A,v):return tuple(dot(row,v) for row in A)
def vm(v,A):return tuple(dot(v,col) for col in zip(*A))
def mm(A,B):return [[dot(row,col) for col in zip(*B)] for row in A]
def outer(a,b):return [[x*y for y in b] for x in a]
def plus(A,B):return [[x+y for x,y in zip(a,b)] for a,b in zip(A,B)]
def lower(A):return all(not x for i,row in enumerate(A) for x in row[i+1:])
def inv_lower(L,direct):
    n=len(L)
    I=eye(n)
    if direct:
        H=[row.copy()+unit for row,unit in zip(L,I)]
        for i in range(n):
            p=H[i][i];assert p
            H[i]=[v/p for v in H[i]]
            for j in range(n):
                if j!=i:
                    z=H[j][i]
                    H[j]=[v-z*w for v,w in zip(H[j],H[i])]
        assert all(H[i][:n]==I[i] for i in range(n))
        return [row[n:] for row in H]
    R=zero(n,n)
    for i in range(n):
        for j in range(i+1):
            R[i][j]=(I[i][j]-dot(L[i][:i],(R[k][j] for k in range(i))))/L[i][i]
    return R
def inter_val(poly,u):return sum((p*u**k for k,p in enumerate(poly)),Q(0))
def partitions(n,lo=1):
    if n==0:yield ()
    for i in range(lo,n+1):
        for right in partitions(n-i,i):
            yield (i,*right)
P=[p for i in range(1,14) for p in partitions(i)]; assert len(P)==372
def bound(g):return 0 if g<4 else 1 if g<8 else 2 if g<11 else 3
def pointwise(vs):return tuple(prod(coords) for coords in zip(*vs))
def poly_stages(g,l,raws,us,n):
    coeff=[Q((-1)**i*(i+l+2),(l+1)*(i+1)) for i in range(bound(g)+1)]
    v=[Q((i+1)*(l+2),i+l+3) for i in range(n)]
    for i,t in zip(raws,us):v[i]=inter_val(coeff,t)
    return tuple(v)

count=pchecks=lowergrade=cubic=sr=0
for (I,J),old_u,(theta,mass,eig) in product(((12,14),(13,14),(15,16)),
        ((2,-3,5,0),(-4,1,-2,0),(1,3,5,7),(-2,-4,1,5)),
        ((Q(2,5),Q(1,7),Q(-1,3)),(Q(-2,3),Q(-1,8),Q(0)))):
    n=19
    x3,i,j,last=2,I-1,J-1,17
    raw=(x3,i,j,last)
    keep=tuple(k for k in range(n) if k!=i)
    gh=keep.index(j); end=keep.index(last)
    us=tuple(map(Q,old_u))
    du=tuple(1/prod(x-y for y in us if x!=y) for x in us)
    assert all(dot(du,(x**k for x in us))==0 for k in range(3))
    assert dot(du,(x**3 for x in us))==1
    d=[Q(0)]*n;u=[Q(0)]*n
    for k,v,t in zip(raw,du,us):d[k],u[k]=v,t
    if not us[-1]:
        bt=(Q(0),Q(0),Q(0),mass)
    else:
        raw_b=tuple(x/y for x,y in zip(du,us))
        bt=tuple(x*mass/sum(raw_b) for x in raw_b)
    assert sum(bt)==mass and all(dot(bt,(x**k for x in us))==0 for k in range(1,4))
    tau=bt[-1]/du[-1]
    Pmat=[]
    for k in keep:
        row=[Q(0)]*n
        if k==j:
            for r,w,D in zip(raw,bt,du):row[r]=(w-tau*D)/mass
        elif k==last:
            for r,w in zip(raw,bt):row[r]=w/mass
        else:row[k]=1
        Pmat.append(row)
    assert all(sum(row)==1 for row in Pmat)
    assert all(not x for k,row in zip(keep,Pmat) for x in row[k+1:])
    L=[[r[k] for k in keep] for r in Pmat]
    assert lower(L) and all(L[k][k] for k in range(n-1))
    R=inv_lower(L,direct)
    E=zero(n,n-1)
    for k,row in zip(keep,R):E[k]=row
    assert mm(Pmat,E)==eye(n-1)
    assert all(not E[k][j1] for k in range(n) for j1,v in enumerate(keep) if v>k)
    Z=tuple(t*(t-us[0]) for t in u)
    assert Z[i] and mv(Pmat,Z)==(Q(0),)*(n-1)
    c=[Q(k,17) for k in range(n)]
    c[18]=1
    for k in raw:c[k]=theta
    cb=tuple(c[k] for k in keep)
    assert all(Pmat[r][l]*c[l]==cb[r]*Pmat[r][l] for r in range(n-1) for l in range(n))
    assert mv(Pmat,c)==cb
    beta=[Q(0)]*(n-1)
    beta[end]=mass
    beta[-1]=Q(1,2)-mass*theta
    beta[0]=1-mass-beta[-1]
    b=vm(beta,Pmat)
    assert beta[-1] and tuple(b[k] for k in raw)==bt and b[18]==beta[-1]
    assert dot(beta,cb)==Q(1,2) and sum(beta)==1
    Abar=zero(n-1,n-1)
    for k in range(1,n-2):
        Abar[k][0]=Q(k,41)
        Abar[k][k]=cb[k]-Abar[k][0]
    Abar[gh+1][gh]=Q(3,7)
    Abar[gh+1][gh+1]-=Q(3,7)
    y=tuple(1-x for x in c);yb=tuple(1-x for x in cb)
    for k in range(n-1):
        Abar[-1][k]=(beta[k]*yb[k]-dot(beta[:-1],(r[k] for r in Abar[:-1])))/beta[-1]
    assert lower(Abar) and tuple(map(sum,Abar))==cb and vm(beta,Abar)==tuple(w*v for w,v in zip(beta,yb))
    lam=[Q(0)]*n
    lam[i]=eig/Z[i];lam[0]=(theta-eig)/Z[i]
    A=plus(mm(mm(E,Abar),Pmat),outer(Z,lam))
    assert lower(A) and tuple(map(sum,A))==tuple(c)
    assert mv(A,Z)==tuple(eig*z for z in Z) and A[i][i]==eig
    assert mm(Pmat,A)==mm(Abar,Pmat) and mm(mm(Pmat,A),E)==Abar
    assert vm(b,A)==tuple(w*v for w,v in zip(b,y))
    assert beta[gh]==0 and vm(beta,Abar)[gh]==0
    count+=1
    for pattern in P:
        vs=[poly_stages(g,r,raw,us,n) for r,g in enumerate(pattern)]
        lhs=mv(Pmat,pointwise(vs));rhs=pointwise([mv(Pmat,v) for v in vs])
        error=tuple(a-b for a,b in zip(lhs,rhs));pchecks+=1
        if sum(pattern)<=11:
            assert not any(error);lowergrade+=1
        else:
            assert not any(v for k,v in enumerate(error) if k!=gh)
            assert dot(beta,error)==0 and dot(beta,mv(Abar,error))==0
        if max(pattern)==13:
            assert pattern==(13,) # sole advance of a grade-12 child at grade 13
            sr+=1
    uu=tuple(u);u2=tuple(q*q for q in u)
    lhs=mv(Pmat,pointwise((uu,u2))); rhs=pointwise([mv(Pmat,v) for v in (uu,u2)])
    err=tuple(a-b for a,b in zip(lhs,rhs))
    assert err[gh]==-tau/mass and not any(v for k,v in enumerate(err) if k!=gh)
    advanced=mv(Abar,err)
    assert any(advanced) and dot(beta,err)==0 and dot(beta,advanced)==0
    cubic+=1

print(f"literal 19→18 signed chronological quotient, row-sum, D1 and A,C intertwinings = {count}")
print(f"grade 0–13 original product controls = {pchecks}; exact through grade eleven {lowergrade}")
print(f"genuinely nonzero grade-twelve ghost defects and nonzero one-step advances killed = {cubic}")
print(f"grade-thirteen sole grade-twelve-child placement controls = {sr}")
print("Three actual eigenline placements contradict the prior native stage floor; no new native run.")
