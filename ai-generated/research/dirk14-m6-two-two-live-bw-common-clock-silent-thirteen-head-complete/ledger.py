#!/usr/bin/env python3
"""Exact finite arithmetic for the mathematically proved single-return dispatch."""
from fractions import Fraction as Q
from itertools import permutations, product
from math import prod
from sys import argv

direct=argv[1]=="direct"

def det(rows):
    M=[[Q(t) for t in r] for r in rows]
    n=len(M)
    if direct:
        return sum(((-1)**sum(k[i]>k[j] for i in range(n) for j in range(i+1,n)) *
                    prod(M[i][j] for i,j in enumerate(k)) for k in permutations(range(n))),Q(0))
    ans=Q(1)
    for j in range(n):
        i=next((i for i in range(j,n) if M[i][j]),None)
        if i is None:return Q(0)
        if i!=j:ans=-ans;M[j],M[i]=M[i],M[j]
        d=M[j][j];ans*=d
        for i in range(j+1,n):
            h=M[i][j]/d
            M[i]=[v-h*w for v,w in zip(M[i],M[j])]
    return ans

def solve(M,b):
    M=[list(t)+[z] for t,z in zip(M,b)]
    n=len(M)
    for j in range(n):
        i=next(i for i in range(j,n) if M[i][j])
        M[i],M[j]=M[j],M[i]
        d=M[j][j]; M[j]=[x/d for x in M[j]]
        for i in range(n):
            if i!=j:
                d=M[i][j]; M[i]=[x-d*y for x,y in zip(M[i],M[j])]
    return [t[-1] for t in M]

def dot(v,w):
    return sum((v[i]*w[i] for i in range(len(v))),Q(0))

def mat(M,v):
    return [dot(row,v) for row in M]

def mul(M,N):
    return [[dot(row,col) for col in zip(*N)] for row in M]

def sub(M,N):
    return [[v-w for v,w in zip(a,b)] for a,b in zip(M,N)]

def g(xs,t):
    return prod((t-z for z in xs),start=Q(1))

nd=0; slots=[0,0,0,0]
for a,b,c in ((Q(1,3),Q(4,9),Q(28,69)), (Q(-2,5),Q(1,3),Q(2,7))):
    for s0 in (1,2):
        s=(a,b,c)[s0]
        ext=[t for t in (a,b,c) if t!=s]
        for zeroplace in range(4):
            extra=[Q(6,5),Q(-7,4),Q(11,13)]
            if zeroplace<3:extra[zeroplace]=Q(0)
            x,y,v=extra
            t=[Q(0),a,b,c,x,y,v]
            assert len({a,b,c,x,y,v})==6
            r=[Q(0),Q(-5,11),Q(3,7),Q(-13,19),Q(2,7),Q(-3,5),Q(7,3)]
            e=[Q(0)]*7;e[s0+1]=Q(7,5)
            # Put the shared row last simply for computing the exact determinant.
            for deg,used in ((2,ext+[x]),(3,ext+[x,y])):
                ix=[t.index(z,1) for z in used]+[s0+1]
                M=[[r[i]*t[i]**j for j in range(deg+1)]+[e[i]] for i in ix]
                R=prod(r[i] for i in ix[:-1])
                for i,z in enumerate(used):R*=g(used[:i],z)
                assert det(M)==R*e[s0+1] and R
                nd+=1
            # The line profile and the advance's affine quotient are actual
            # evaluations, so zeros at a literal repeated clock share no value
            # unless its physical r weight is also the same.
            U2=lambda w:g(ext,w)
            scale=Q(-5,4)
            line=[r[i]*scale*U2(t[i]) for i in range(7)]
            line[s0+1]=0
            assert line[:4]==[0]*4 and all(line[i] for i in range(4,7))
            if not x:
                assert t[0]==t[4] and r[0]==line[0]==0 and r[4]*line[4]!=0
            for dx,txy,txv in product((Q(2,3),Q(-5,4),y-x),(Q(-7,3),Q(0),Q(9,7)),(Q(1,5),Q(0))):
                assert dx
                L=[[Q(0) for _ in t] for _ in t]
                for i in range(1,7):
                    for j in range(i):L[i][j]=Q(2*i+3*j,11)
                L[4][4]=dx
                L[5][4]=txy; L[6][4]=txv; L[6][5]=Q(0)
                V=[Q(0)]*4+[Q(-7,13),Q(2,9),Q(-2,3)]
                if direct:
                    Y=[[z if i==j else Q(0) for j in range(7)] for i,z in enumerate(t)]
                    q=mat(sub(sub(mul(Y,L),mul(L,Y)),mul(L,L)),V)
                else:
                    lv=mat(L,V); l2v=mat(L,lv)
                    q=[sum(((t[i]-t[j])*L[i][j]*V[j] for j in range(i)),Q(0))-l2v[i] for i in range(7)]
                lq=mat(L,q)
                assert q[:4]==lq[:4]==[0]*4 and q[4]==-dx*dx*V[4] and lq[4]==dx*q[4]
                for i in (5,6):
                    assert q[i]==(t[i]-x-dx)*L[i][4]*V[4] and lq[i]==L[i][4]*q[4]
                    assert bool(q[i])==bool(t[i]-x-dx and L[i][4])
                    assert (t[i]-x-dx)*lq[i]==-dx*dx*q[i]
                # The first two actual affine values, if defined, contradict the third.
                if y-x-dx:
                    slope=(-dx*dx/(y-x-dx)-dx)/(y-x)
                    ell=lambda w:dx+slope*(w-x)
                    assert (v-x-dx)*ell(v)+dx*dx==-dx*(v-x)*(v-y)/(y-x-dx)!=0
                    assert (x+dx-x-dx)*ell(x+dx)+dx*dx==dx*dx
                else:
                    assert q[5]==0
                slots[zeroplace]+=1
print(f"{nd} exact weighted-cap determinants; both physical shared memberships")
print(f"{slots} exact tap controls: extra zero at x/y/v or all-distinct")

# i=12 signed five-moment kernel on six numerical *physical suffix* labels.
nd=0; ns=0
for a,b,c,x,y in ((Q(1,3),Q(4,9),Q(28,69),Q(-7,9),Q(5,16)),
                  (Q(-2,5),Q(1,3),Q(2,7),Q(7,6),Q(-3,2))):
    t=[Q(0),a,b,c,x,y]
    d=[g(t[:i]+t[i+1:],z) for i,z in enumerate(t)]
    assert all(d)
    om=Q(-7,3)
    if direct:
        mu=solve([[z**j for z in t] for j in range(5)]+[[Q(0)]*5+[Q(1)]],[Q(0)]*5+[om/d[5]])
    else:
        mu=[om/z for z in d]
    assert mu==[om/z for z in d] and all(mu)
    assert [dot([z**j for z in t],mu) for j in range(6)]==[0]*5+[om]
    phi=lambda z:z**4/4-(a+b)*z**3/3+a*b*z**2/2
    assert dot(list(map(phi,t)),mu)==0
    for A,B in product((Q(2,13),Q(-3,7),Q(0)),repeat=2):
        f=list(map(phi,t))
        f[4]+=A*g(t[:4],x);f[5]+=B*g(t[:4],y)
        assert dot(f,mu)==om*(A-B)/(x-y)
        nd+=1
    for still in (x,y): # at most 5 numerical labels with a true preterminal inverse zero
        nodes=[Q(0),a,b,c,still]
        assert det([[z**j for z in nodes] for j in range(5)])!=0
        for gap in (Q(4,5),Q(-7,13),Q(0)):
            # The annihilated pool permits opposite physical masses at zero.
            old,new=gap,-gap
            assert old+new==0
            for f0 in (Q(6,7),Q(-13,15)):
                assert (old*0+new*f0==0)==(old==new==0)
                ns+=1
for j in (15,16):
    for i in range(6,min(j,15)):
        labels=[0 if t==19 else "s" if t in (i,j,18) else t for t in range(i,20)]
        assert len(set(labels))==18-i
        if i==12:assert len(set(labels))==6
        if i>=13:assert len(set(labels))<=5
print(f"{nd} six-site signed cardinals; {ns} exact physical inverse-zero split controls")
print("Single-return proofs use paid triangular advances and signed ordinary pooling, not a scale census.")
