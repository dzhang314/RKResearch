#!/usr/bin/env python3
"""Standalone non-AP causal lower control and actual whole copies."""
from fractions import Fraction as Q
from itertools import combinations
from math import gcd, factorial, prod
def mul(p,q):
    r=[Q(0)]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q):r[i+j]+=a*b
    return tuple(r)
def poly(zeros):
    p=(Q(1),)
    for y in zeros:p=mul(p,(-y,Q(1)))
    return p
def val(p,x):
    r=Q(0)
    for a in p[::-1]:r=r*x+a
    return r
def prim(p):return (Q(0),)+tuple(a/(i+1) for i,a in enumerate(p))
def integra(p):return val(prim(p),Q(1))
def card(xs):
    return tuple(tuple(a/prod(x-y for y in xs if y!=x)
              for a in poly(tuple(y for y in xs if y!=x))) for x in xs)
def unpaid(d):
    if d==0:return 0
    while (s:=gcd(d,factorial(12)))>1:d//=s
    return abs(d)
def paid(a):return unpaid(a.denominator)==1
def unit(a):return paid(a) and unpaid(a.numerator)==1

from pathlib import Path
from math import lcm
import json,sys
cardinals=card
ev=val
strip=unpaid
def lin(A,v):
    return [sum(a*b for a,b in zip(row,v,strict=True)) for row in A]
def xgcd(a,b):
    if a and b%a==0:
        return ((1 if a>0 else -1),0,abs(a))
    old_r,r,u,s,v,t=a,b,1,0,0,1
    while r:
        q,rem=divmod(old_r,r)
        old_r,r=r,rem
        u,s=s,u-q*s
        v,t=t,v-q*t
    return (-u,-v,-old_r) if old_r<0 else (u,v,old_r)
def constructor_old():
    c=list(map(Q,('0','1/40','1/20','1/10','1/24','1/8','1/4','3/8','1/2','1/3')))
    P=(0,5,6,7,8,9)
    donor=((),(0,1),(0,1,2),(0,2,3),(0,2,3,4),(0,3,4,5),
           (0,3,4,5,6),(0,3,4,5,7),(0,5,6,7,8),P)
    A=[[Q(0)]*10 for _ in c]
    for i in range(1,10):
        for j,L in zip(donor[i],card(tuple(c[k] for k in donor[i])),strict=True):
            A[i][j]=val(prim(L),c[i])
    assert all(paid(a) for row in A for a in row)

    return A,c,P

C=tuple(map(Q,('1/18','1/6','1/4','1/3','1/2','2/3','5/6')))
H=tuple(map(Q,(0,-1,20,-120,300,-330,132)))
def integral_weights(C,H,theta):
    B=(Q(0),*C)
    M=poly(B)
    score=[(integra(mul(M,p))-theta*ev(M,Q(1))*ev(p,Q(1)))/ev(M,x)
           for x,p in zip(H,card(H),strict=True)]
    w0=[integra(p)-theta*ev(p,Q(1))-sum(v*ev(p,x) for v,x in zip(score,H,strict=True)) for p in card(B)]
    W=dict(zip((Q(1),*B,*H),(theta,*w0,*score),strict=True))
    assert all(map(paid,W.values()))
    assert all(sum(w*x**k for x,w in W.items())==Q(1,k+1) for k in range(12))
    return W

def delta(C):
    weight=(Q(0),Q(1),Q(-3),Q(3),Q(-1))
    return [-integra(mul(weight,p))/(6*x) for p,x in zip(card(C),C,strict=True)]
head=tuple(map(Q,('-1/2','-1/6','7/18','7/6')))
gh=(Q(1,18),Q(1,6))
r,z,u=Q(1,4),Q(1,2),Q(1,3)
theta=Q(1,12)
Wtab=integral_weights(C,head,theta)
hs=[strip(Wtab[h].numerator) for h in head]
assert all(gcd(a,b)==1 for a,b in combinations(hs,2))
Delta=dict(zip(C,delta(C),strict=True))
x=(Q(1),*head,*gh,Q(2,3),Q(5,6),u,z,r)
y=tuple(1-t for t in x)
ww=tuple(Wtab[t] for t in x)
n=len(x);assert n==12
D=[Delta.get(z,Q(0)) for z in x]
Gs=[a*b**3/6+d for a,b,d in zip(ww,y,D,strict=True)]
W=[[w*a**j for w,a in zip(ww,y,strict=True)] for j in range(5)]

def add_solutions(solutions):
    v,den=None,None
    for u0 in solutions:
        d=lcm(*(a.denominator for a in u0))
        if v is None:
            v,den=u0,d
        else:
            p,q,g=xgcd(den,d)
            assert p*den+q*d==g
            v=[(p*den*a+q*d*b)/g for a,b in zip(v,u0,strict=True)]
            den=lcm(*(a.denominator for a in v))
        if strip(den)==1:return v
    raise AssertionError('no split')

def paid4(target):
    vals=[]
    for kept in combinations(range(5),4):
        R=[Q(0)]*5
        p=cardinals(tuple(y[i] for i in kept))
        for i,v in zip(kept,p,strict=True):
            R[i]=sum(a*b for a,b in zip(v,target,strict=True))/ww[i]
        assert lin([[p[i] for i in range(5)] for p in W[:4]],R)==target
        vals.append(R)
    return add_solutions(vals)

K=[[Q(0)]*n for _ in range(n)]
B=(W[1],[a/2 for a in W[2]],[a/3+g for a,g in zip(W[3],Gs,strict=True)],
   [b/4+Q(3,2)*a*g for a,b,g in zip(y,W[4],Gs,strict=True)])
for i in range(1,5):
    K[i][i]=y[i]/2;K[i][0]=ww[i]*y[i]/(2*ww[0])
for i in range(5,n):
    K[i][i]=y[i]/4
    K[i][:5]=paid4([b[i]-K[i][i]*w[i] for b,w in zip(B,W[:4],strict=True)])
assert all(lin(K,w)==b for w,b in zip(W[:4],B,strict=True))
assert lin(K,D)==[a*d/4 for a,d in zip(y,D,strict=True)]
assert lin(K,Gs)==[a*g/2 for a,g in zip(y,Gs,strict=True)]
assert all(sum(g*a**j for a,g in zip(x,Gs,strict=True))==0 for j in range(1,9))
assert all(map(paid,[a for row in K for a in row]))
p=17
f=lambda q:q.numerator*pow(q.denominator,-1,17)%17
assert f(Wtab[Q(-1,6)])==0

# Real forward assembly and three literal row merges.
A0,old,P=constructor_old()
ell=cardinals(tuple(old[i] for i in P)); ellI=[prim(v) for v in ell]
sig=A0[old.index(r)][:]
for j,p0 in zip(P,ellI,strict=True):sig[j]-=ev(p0,r)
H0=ev(H,r)
eta=lambda v:(ev(H,v)-(Q(1,42)/theta if v==1 else 0))/H0
A0[-1]=[a+eta(u)*b for a,b in zip(A0[-1],sig,strict=True)]
Fwd=x[::-1]
T=[[K[n-1-j][n-1-i] if j<=i else Q(0) for j in range(n)] for i in range(n)]
raw=[r+[Q(0)]*n for r in A0]
for i,v in enumerate(Fwd):
    v0=[e*eta(v) for e in sig]
    for j,p0,p1 in zip(P,ell,ellI,strict=True):
        v0[j]+=ev(p1,v)-sum(T[i][k]*ev(p0,Fwd[k]) for k in range(i+1))
    raw.append(v0+T[i])
b=[Wtab[0]]+[Q(0)]*9+list(ww[::-1])
sc=old+list(Fwd)
assert lin(raw,[Q(1)]*22)==sc
assert [Fwd[0],Fwd[1],Fwd[2]]==[r,z,u]
copy=tuple(old.index(z0) for z0 in (r,z,u))
for i,k in enumerate(copy):
    p0=[Q(0)]*22
    for j in range(i+1):
        p0[10+j]+=T[i][j]
        p0[copy[j]]-=T[i][j]
    assert raw[10+i]==[a+d for a,d in zip(raw[k],p0,strict=True)]
for k,i in enumerate(copy):
    for row in raw:row[i]+=row[10+k]
    b[i]+=b[10+k]
keep=[i for i in range(22) if i not in (10,11,12)]
A=[[raw[i][j] for j in keep] for i in keep]; b=[b[j] for j in keep]; c=[sc[j] for j in keep]
assert len(A)==19 and A[0][0]==0 and A[1][1]==Q(1,80)
assert lin(A,[Q(1)]*19)==c
assert all(not any(row[i+1:]) for i,row in enumerate(A))
allD=lcm(*(v.denominator for v in (*b,*(a for row in A for a in row))))
assert strip(allD)==1
literal=dict(scope='lower flag positive control; NOT order twelve',
             c=list(map(str,c)), b=list(map(str,b)), A=[list(map(str,row)) for row in A], common_denominator=allD)
Path(sys.argv[1] if len(sys.argv)>1 else 'lower-tableau.json').write_text(json.dumps(literal,separators=(',',':'))+'\n')
print('19-row literal, all six lower reverse actions, three whole merges, denominator',allD)
print('head -1/6 has score zero modulo 17')
