#!/usr/bin/env python3
"""Standalone rational DIRK12 construction using three actual whole-row merges."""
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

from math import lcm
from pathlib import Path
from sys import argv
import json
pmul=mul
ev=val
cardinals=card
strip=unpaid
def prodpoly(ls):
    p=(Q(1),)
    for z in ls:p=pmul(p,z)
    return p
def lin(A,v):
    return [sum(a*b for a,b in zip(row,v,strict=True)) for row in A]
def xgcd(a,b):
    if a and b%a==0:
        return ((1 if a>0 else -1),0,abs(a))
    old_r,r,u,s,v,t=a,b,1,0,0,1
    while r:
        q,rem=divmod(old_r,r)
        old_r,r=r,rem
        u,s,v,t=s,u-q*s,t,v-q*t
    return (-u,-v,-old_r) if old_r<0 else (u,v,old_r)
def replay(A):
    F=[]
    for k in range(1,8):
        new=[]
        def rec(n,i,d,f):
            if n==0:
                new.append((k,k*d,f,[sum(b*a for a,b in zip(f,row,strict=True)) for row in A]))
                return
            for j in range(i,len(F)):
                m,c,y,z=F[j]
                if m>n:break
                rec(n-m,j,d*c,[u*v for u,v in zip(f,z,strict=True)])
        rec(k-1,0,1,[Q(1)]*10)
        assert len(new)==(1,1,2,4,9,20,48)[k-1]
        F.extend(new)
    return F

def make_old():
    c=list(map(Q,('0','1/30','1/15','2/15','1/18','1/6','1/4','1/3','1/2','2/3')))
    P=(0,5,6,7,8,9)
    donor=((),(0,1),(0,1,2),(0,2,3),(0,2,3,4),(0,3,4,5),
           (0,3,4,5,6),(0,3,4,5,7),(0,5,6,7,8),P)
    A=[[Q(0)]*10 for _ in c]
    for i in range(1,10):
        for j,L in zip(donor[i],card(tuple(c[k] for k in donor[i])),strict=True):
            A[i][j]=val(prim(L),c[i])
    assert all(paid(a) for row in A for a in row)

    F=replay(A)
    for sz,g,v,_ in F:
        assert all(v[j]==Q(sz,g)*c[j]**(sz-1) for j in (P if sz<=6 else (8,9)))
    return A,c,P,F

def delta(C):
    J=(Q(0),Q(1),Q(-3),Q(3),Q(-1))
    return [-integra(pmul(J,L))/(6*a) for a,L in zip(C,cardinals(C),strict=True)]


C=tuple(map(Q,('1/18','1/6','1/4','1/3','1/2','2/3','5/6')))
DE=dict(zip(C,delta(C),strict=True))
g,k,r,z,u=map(Q,('1/6','1/4','1/3','1/2','2/3'))
R,M0=Q(1,18),Q(5,6)
MOM=lambda p:sum(v/Q(i+1) for i,v in enumerate(p))
FORWARD=(u,z,r)
H_JAC=tuple(map(Q,(0,-1,20,-120,300,-330,132)))

def inner(a,b):return sum(s*t for s,t in zip(a,b,strict=True))

def data(h,b,nontraps):
    x=(Q(1),*h,*nontraps,*FORWARD)
    assert len(x)==11 and set(x)==set(b)-{0}
    y=tuple(1-c for c in x)
    assert b[1]
    W=[[b[q]*(1-q)**j for q in x] for j in range(6)]
    D=[DE.get(q,Q(0)) for q in x]
    G=[w/6+d for w,d in zip(W[3],D,strict=True)]
    U=[q*d for q,d in zip(x,D,strict=True)]
    XG=[q*w for q,w in zip(x,G,strict=True)]
    Ki=[[Q(0)]*11 for _ in x]
    headc=cardinals(y[:4])
    R01=W[1],[b/2 for b in W[2]], [w/2+d for w,d in zip(W[3],D,strict=True)], \
       [w/2+Q(3,2)*t*d for w,t,d in zip(W[4],y,D,strict=True)]
    for i in range(1,4):
        Ki[i][i]=y[i]/2; Ki[i][0]=b[x[i]]*y[i]/(2*b[1])
    for i in range(4,11):
        Ki[i][i]=y[i]/4
        rhs=[c[i]-Ki[i][i]*d[i] for c,d in zip(R01,W[:4],strict=True)]
        for j,p in enumerate(headc):
            Ki[i][j]=inner(p,rhs)/b[x[j]]
    assert all(lin(Ki,W[j])==rhs for j,rhs in enumerate(R01))
    assert lin(Ki,D)==[a*b/4 for a,b in zip(y,D,strict=True)]

    def delta(i):
        """Direction with true XΔ action 1, existing nontrap #0 is paid."""
        z=[Q(0)]*len(x)
        z[4]=-1/(D[4]*(x[i]-x[4]))
        z[i]=1/(D[i]*(x[i]-x[4]))
        for j,p in enumerate(headc):
            z[j]=-sum(z[k]*b[x[k]]*val(p,y[k]) for k in (4,i))/b[x[j]]
        assert all(not inner(z,w) for w in (*W[:4],D))
        assert inner(z,U)==1
        return z
    vary={i:delta(i) for i in range(5,11)}
    return x,y,W,D,G,U,XG,Ki,vary
def solve(C,t):
    # C is a list of independent columns, possible overdetermined rows.
    m,n=len(t),len(C)
    A=[[*z,b] for z,b in zip(zip(*C,strict=True),t,strict=True)]
    for j in range(n):
        i=next(i for i in range(j,m) if A[i][j])
        A[j],A[i]=A[i],A[j]
        r=A[j][j]
        A[j]=[p/r for p in A[j]]
        for i in range(m):
            if i!=j and (a:=A[i][j]):A[i]=[p-a*q for p,q in zip(A[i],A[j],strict=True)]
    assert all(not any(v) for v in A[n:])
    return [v[-1] for v in A[:n]]

def build(ts,chron):
    assert sum(ts)==21 and set(chron[:2])=={k,M0} and set(chron)=={g,k,R,M0}
    h=tuple(1-1/t for t in ts)
    points=(Q(0),Q(1),*C,*h)
    assert len(set(points))==12
    weights=dict(zip(points,map(MOM,cardinals(points)),strict=True))
    assert all(weights[q] for q in (Q(1),*h))
    x,y,W,D,G,U,XG,Ki,vary=data(h,weights,chron)
    assert all(sum(w*q**d for q,w in weights.items())==Q(1,d+1) for d in range(12))
    # This is precisely the actual corrected old grade-six band.
    pp=poly((Q(0),z))
    tt=pmul(pp,poly((r,u)))
    basis=[pp,tt,(Q(0),)+tt,(Q(0),Q(0))+tt]
    T=[tuple(val(f,q) for q in x) for f in basis]
    assert all(val(f,Q(0))==val(f,z)==0 and val(f,u)==-2*val(f,r) for f in basis)
    q4=lin(T,[a/5-b for a,b in zip(W[5],lin(Ki,W[4]),strict=True)])
    q5=lin(T,[-v for v in lin(Ki,XG)])
    qU=[b+a/6 for a,b in zip(q4,q5,strict=True)]
    vU=vary[5]
    beta=inner(vU,W[4])
    a4=inner(vary[6],W[4])-beta
    assert a4
    v4=[(a-b)/a4 for a,b in zip(vary[6],vU,strict=True)]
    assert inner(v4,W[4])==1 and inner(v4,U)==0
    J=(5,6,7,10); I=(6,7,10)
    cols=lambda ids:[tuple(t[i] for t in T) for i in ids]
    q4pure=[a-beta*u0 for a,u0 in zip(q4,qU,strict=True)]
    M=solve(cols(J),qU)
    N=solve(cols(I),q4pure)
    for i,c in zip(J,M,strict=True): Ki[i]=[v+c*w for v,w in zip(Ki[i],vU,strict=True)]
    for i,c in zip(I,N,strict=True): Ki[i]=[v+c*w for v,w in zip(Ki[i],v4,strict=True)]
    assert all(not any(row[i+1:]) for i,row in enumerate(Ki))
    assert lin(T,lin(Ki,W[4]))==[inner(t,W[5])/5 for t in T]
    assert lin(T,lin(Ki,XG))==[Q(0)]*4
    assert lin(Ki,G)==[y0*gg/2 for y0,gg in zip(y,G,strict=True)]
    assert lin(Ki,D)==[y0*d/4 for y0,d in zip(y,D,strict=True)]
    assert all(not sum(q**j*d0 for q,d0 in zip(x,G,strict=True)) for j in range(1,9))

    # Literal old bank, actual quiet rank-one injection and whole-row redirects.
    Aold,old,ports,F=make_old()
    p=cardinals(tuple(old[i] for i in ports)); P=tuple(map(prim,p))
    sig=Aold[old.index(r)][:]
    for j,L in zip(ports,P,strict=True):sig[j]-=val(L,r)
    assert all(not inner(v,sig) for sz,_,v,_ in F if sz<=5)
    H=H_JAC
    eta=lambda q:(val(H,q)-(Q(1,42)/weights[1] if q==1 else 0))/val(H,r)
    assert (eta(r),eta(z),eta(u))==(1,0,-2)
    assert all(not sum(eta(a)*v for a,v in zip(x,p0,strict=True)) for p0 in (*W,G,*[[a**j*b for a,b in zip(x,G,strict=True)] for j in (1,2)]))
    Aold[-1]=[a+eta(u)*v for a,v in zip(Aold[-1],sig,strict=True)]
    Fox=x[::-1]
    n=len(x); nr=10+n
    T0=[[Ki[n-1-j][n-1-i] if j<=i else Q(0) for j in range(n)] for i in range(n)]
    Raw=[row+[Q(0)]*n for row in Aold]
    for i,a in enumerate(Fox):
        row=[eta(a)*v for v in sig]
        for j,l,L in zip(ports,p,P,strict=True):
            row[j]+=val(L,a)-sum(T0[i][k]*val(l,Fox[k]) for k in range(i+1))
        Raw.append(row+T0[i])
    C0=old+list(Fox)
    B0=[weights[0]]+[Q(0)]*9+[weights[a] for a in Fox]
    assert lin(Raw,[Q(1)]*nr)==C0
    copies=tuple(old.index(p) for p in (r,z,u))
    for i,a in enumerate(copies):
        v=[Q(0)]*nr
        for j in range(i+1):
            v[10+j]+=T0[i][j]; v[copies[j]]-=T0[i][j]
        assert Raw[10+i]==[b+w for b,w in zip(Raw[a],v,strict=True)]
    for i,a in enumerate(copies):
        for row in Raw:row[a]+=row[10+i]
        B0[a]+=B0[10+i]
    keep=[i for i in range(nr) if i not in (10,11,12)]
    A0=[[Raw[i][j] for j in keep] for i in keep]; b0=[B0[i] for i in keep]; c0=[C0[i] for i in keep]
    assert len(A0)==18 and lin(A0,[Q(1)]*18)==c0
    assert all(not any(row[i+1:]) for i,row in enumerate(A0))
    assert (A0[0][0],A0[1][1])==(0,Q(1,60))
    Den=lcm(*(v.denominator for v in (*b0,*(a for row in A0 for a in row))))
    bs=13*sum(a*c**12 for a,c in zip(b0,c0,strict=True))-1
    ti=[Q(1)]*18
    for _ in range(12):ti=lin(A0,ti)
    tal=factorial(13)*inner(b0,ti)-1
    mi=130*inner(b0,[a*a*v for a,v in zip(c0,lin(A0,[a**9 for a in c0]),strict=True)])-1
    G0=gcd(bs.numerator,tal.numerator,mi.numerator)
    res=dict(order=12,stages=18,c=list(map(str,c0)),b=list(map(str,b0)),
             A=[list(map(str,row)) for row in A0],common_denominator=Den,
             scaled_next_bush=str(bs),scaled_next_tall=str(tal),scaled_next_mixed=str(mi),next_num_gcd=G0)
    print('proper heads',h,'reverse nontrap order',chron,'θ',weights[1])
    print('reverse pure W4 scale',a4,'literal copies',copies,'D',Den,'unpaid part',unpaid(Den))
    print('scaled next bush, tall, mixed/gcd:',bs,tal,mi,G0)
    return res

if __name__=='__main__':
    T=tuple(map(Q,argv[1].split(','))) if len(argv)>1 else (Q(4),Q(7),Q(10))
    CH=tuple(map(Q,argv[2].split(','))) if len(argv)>2 else (k,M0,R,g)
    J=build(T,CH)
    Path(argv[3] if len(argv)>3 else 'tableau18.json').write_text(json.dumps(J,separators=(',',':'))+'\n')
