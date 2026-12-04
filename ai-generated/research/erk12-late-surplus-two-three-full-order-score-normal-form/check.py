#!/usr/bin/env python3
"""Exact original-tree replay of both shear principles, including accumulated errors."""
from functools import lru_cache
from math import prod

def trs(n):
    bank=[[()]]
    for q in range(1,n+1):
        earlier=[(j+1,t) for j,ts in enumerate(bank) for t in ts]
        def gen(left,start):
            if not left:yield ()
            else:
                for i in range(start,len(earlier)):
                    cost,t=earlier[i]
                    if cost>left:break
                    for u in gen(left-cost,i):yield (t,)+u
        bank.append(list(gen(q,0)))
    return bank
def mm(A,B):return [list(map(lambda col:sum(a*b for a,b in zip(row,col)),zip(*B))) for row in A]
def mv(A,v):return [sum(a*b for a,b in zip(row,v)) for row in A]
def dot(u,v):return sum(a*b for a,b in zip(u,v))
def weights(A,bank):
    n=len(A); values={};av={}
    for ts in bank:
        for t in ts:
            v=[prod(av[u][i] for u in t) for i in range(n)]
            values[t]=v;av[t]=mv(A,v)
    return values
def run():
    n=19;identity=lambda:[[int(i==j) for j in range(n)] for i in range(n)]
    A=[[0]*n for _ in range(n)]
    for i in range(1,14):A[i][i-1]=1
    A[14][6]=1;A[15][1]=1;A[16][15]=1;A[17][15]=-1;A[17][0]=2;A[18][0]=1
    b=[0]*n;b[0]=3;b[16:]=[1,1,1]
    c=list(map(sum,A));assert [dot(b,v) for v in zip(*A)]==[x*(1-y) for x,y in zip(b,c)]
    assert c[6]==c[14]==c[15]==1 and not b[15]
    bank=trs(11);assert list(map(len,bank))==[1,1,2,4,9,20,48,115,286,719,1842,4766] and sum(map(len,bank))==7813
    old=weights(A,bank)
    assert all(v[6]==v[14] for ts in bank[:7] for t in ts for v in [old[t]])
    assert any(old[t][6]!=old[t][14] for t in bank[7])
    assert all(v[6]==v[15] for ts in bank[:3] for t in ts for v in [old[t]])
    assert any(old[t][6]!=old[t][15] for t in bank[3])
    eye=identity();one=[1]*n;u=[int(i==15) for i in range(n)]
    for typ in ['matched','mixed']:
        S=identity();R=identity()
        if typ=='matched':
            S[14][6]=2;S[14][14]=-1;R=[v[:] for v in S]
        else:
            S[15][14]=3;S[15][6]=-3;R[15][14]=-3;R[15][6]=3
        assert mm(S,R)==mm(R,S)==eye and mv(S,one)==one and mv(S,c)==c
        A1=mm(mm(S,A),R);b1=[dot(b,z) for z in zip(*R)]
        assert mv(A1,one)==c and [dot(b1,v) for v in zip(*A1)]==[x*(1-y) for x,y in zip(b1,c)]
        obs=weights(A1,bank); counts=[0]*12; propagated=0;U=mv(A1,u)
        for l,ts in enumerate(bank):
            for t in ts:
                vv=old[t];w=obs[t];err=[a-h for a,h in zip(w,mv(S,vv))]
                assert dot(b1,w)==dot(b,vv)
                if any(err):
                    counts[l]+=1;assert typ=='mixed' and l>=10
                    a=err[15];D=[j-a*h for j,h in zip(err,u)]
                    if l==10:assert not any(D)
                    else:
                        b0=D[16]; assert U[16]==1 and D==[b0*h for h in U]
                        propagated+=int(b0!=0)
        if typ=='matched':assert not any(counts)
        else:assert b1[15]==0 and not dot(b1,U) and counts[10] and counts[11] and propagated
        print(typ,': all 7813 elementary weights equal; grade 10/11 vector mismatch counts',counts[10:],'nonzero propagated grade-11 terms',propagated)
    # Literal score transformations for the exceptional two pairs. C(v)
    # is constant on all four involved coordinates; c,b,A outside are irrelevant.
    from fractions import Fraction as Q
    beta,sigma,eps,h18=map(Q,[14,9,8,4])
    B=[-beta,beta,eps,0];g=[-(beta-sigma),beta-sigma,eps,0];h=[-beta/2,beta/2,-h18,h18]
    for col in [B,g,h]:
        new=Q(col[3])/(-2*h18/eps);col[2]+=col[3]-new;col[3]=new
    assert h[3]==-eps/2 and B[2]-2*h[2]==0
    for col in [B,g,h]:
        delta=beta*col[2]/eps;col[0]+=delta;col[1]-=delta
    assert B[1]==h[1]==0 and g[1]==-sigma and B[2]==g[2]==eps
    print('exceptional raw-15/clean-16-and-18: beta removed, sigma and epsilon survive unchanged, h15 = b16 = 0')
if __name__=='__main__':run()
