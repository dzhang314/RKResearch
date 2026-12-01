"""Actual 24→20 active-origin example and independent full size-ten census."""
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
from hashlib import sha256
from math import prod
import os
from runpy import run_path
from flint import arb,arb_mat,ctx
ctx.prec=270
R=Path(os.getenv('RK_RESEARCH_DIR',str(Path(__file__).resolve().parent.parent)))
anchor=R/'erk12-twenty-f9-r4-radau-eleven'/'profiles.py'
assert sha256(anchor.read_bytes()).hexdigest()=='d5ccd2d94f75161bfcf4e0430e335f2e6eb42c89c4d67ae229a77f6d6ed69adb'
source=run_path(str(anchor))
Z,O=arb(0),arb(1)
def rat(q):
    q=F(q)
    return arb(q.numerator)/q.denominator
def dot(a,b):
    return sum((x*y for x,y in zip(a,b,strict=True)),Z)
def nz(a):
    return not a.contains(0)
def ev(f,t):
    z=0*t
    for c in reversed(f):z=z*t+c
    return z
def prim(f):
    return [0*f[0]]+[x/(i+1)for i,x in enumerate(f)]
def nodal(ys):
    a=[O]
    for y in ys:
        b=[Z]*(len(a)+1)
        for i,v in enumerate(a):b[i]-=y*v;b[i+1]+=v
        a=b
    return a

P6=list(map(F,'7/1716 -14/143 105/143 -350/143 105/26 -42/13 1'.split()))
def mesh():
    assert all(sum(p/(i+j+2)for i,p in enumerate(P6))==0 for j in range(6))
    wins=[(73,74),(230,231),(441,442),(663,664),(851,852),(970,971)]
    ys=[Z]
    for a,b in wins:
        a,b=F(a,1000),F(b,1000)
        va=ev(P6,a); assert va*ev(P6,b)<0
        for _ in range(215):
            m=(a+b)/2;v=ev(P6,m)
            assert v
            if v*va>0:a,va=m,v
            else:b=m
        ys.append(arb(rat((a+b)/2),rat((b-a)/2)))
    assert all(ys[i]<ys[i+1]for i in range(len(ys)-1)) and ys[-1]<1
    w=[]
    for i,y in enumerate(ys):
        Q=nodal(z for j,z in enumerate(ys)if i!=j)
        w.append(ev(prim(Q),O)/ev(Q,y))
    assert all(x>rat(F(1,100))for x in w)
    return ys,w
def old(a,b,r):
    g=r*r*(3*b-2*r)/(6*a*(b-a)); h=r*r*(2*r-3*a)/(6*b*(b-a))
    e=-a*a/2
    v=(-g*e/h+b*b/2)/a
    M=[[],[a],[b-v,v],[r-g-h,g,h]]
    y=[Z,a,b,r]
    D=arb_mat([[O,x,x*x,d]for x,d in zip(y,[Z,e,v*a-b*b/2,Z],strict=True)]).inv()
    D=[[D[i,j]for j in range(4)]for i in range(3)]
    assert all((ev(prim(f),r)-t).contains(0)for f,t in zip(zip(*D),M[-1]+[Z],strict=True))
    return M,D

def scalar(ys,w,so,rid,d):
    r=ys[rid]
    x=[1-z for z in ys]
    kp=lambda t:t*(t-d)*(2*t-d)
    Q=nodal(ys)
    Qp=[i*v for i,v in enumerate(Q)if i]
    raw=[w[i]*kp(x[i])*ev(Qp,ys[i])for i in range(7)]
    assert all(nz(a)for a in raw)
    R=[1/a for a in raw]
    # Inputs B,YB, both actual members of V3.
    P=[[Z,-r,O],[Z,Z,-r,O]]
    l,t=so[:2]
    assert (ev(prim(P[0]),ys[l])*ev(prim(P[1]),ys[t])-
        ev(prim(P[0]),ys[t])*ev(prim(P[1]),ys[l])).abs_lower()>rat(F(1,10000))
    A=[[Z]*7 for _ in range(7)]  # exact second tap zero
    B=arb_mat([[ev(v,ys[l]),ev(v,ys[t])]for v in P]).inv()
    def delta(f,j):
        q=(ys[j]-ys[t])/(ys[l]-ys[t])
        z=(ys[j]-ys[l])/(ys[t]-ys[l])
        return R[j]*(-q*ev(prim(f),ys[l])/R[l]-z*ev(prim(f),ys[t])/R[t])
    for i,j in enumerate(so[2:],2):
        a,b=[ev(prim(f),ys[j])+delta(f,j)for f in P]
        A[i][0]=B[0,0]*a+B[0,1]*b
        A[i][1]=B[1,0]*a+B[1,1]*b
    assert so[2]==0
    A[3][2]=rat(F(1,10))
    assert nz(delta(P[0],0)) and nz(A[3][2]*delta(P[0],0))
    for f in P:
        vv=[ev(f,ys[j])for j in so]
        for i,j in enumerate(so):
            assert (dot(A[i],vv)-ev(prim(f),ys[j])-delta(f,j)).contains(0)
        for j in range(5):
            assert sum((w[i]*kp(x[i])*x[i]**j*delta(f,i)for i in range(7)),Z).contains(0)
    print('true rank-two cubic ingress and nonzero actual origin receive/transmit',
          delta(P[0],0).str(12),(A[3][2]*delta(P[0],0)).str(12))
    return A

def physical(ys,w,so,labels,L,D,G,d):
    ff,df,_=source['front']()
    ff=[[d*rat(t)for t in q]for q in ff]
    dfcols=list(zip(*[[rat(x)/d**j for x in row]for j,row in enumerate(df)],strict=True))
    dr=list(zip(*D,strict=True))
    nn=15
    match=[8+so.index(j)for j in labels]
    T=[row+[Z]*(nn-len(row))for row in L+L]
    W=[O]*4+[-O]*4+[w[i]for i in so]
    yc=[ys[i]for i in labels]*2+[ys[i]for i in so]
    for i,k in enumerate(so):
        row=[ev(prim(f),ys[k])for f in dr]+[Z]*11
        for j in range(i):
            a=G[i][j]
            row[8+j]+=a
            for q,f in enumerate(dr):row[q]-=a*ev(f,ys[so[j]])
            for q,l in enumerate(match):
                if l==8+j:
                    row[q]+=a/w[so[j]];row[q+4]-=a/w[so[j]]
        T.append(row)
    for i,row in enumerate(T):
        assert all(x.is_zero()for x in row[i:])
        assert (sum(row,Z)-yc[i]).contains(0)
        for j,l in enumerate(match):assert (row[4+j]/W[4+j]-row[l]/W[l]).contains(0)
    raw=list(ff);weights=[Z]*9;xp=[1-u for u in yc]
    for j in range(14,-1,-1):
        prev=list(range(14,j,-1))
        q=[W[k]*T[k][j]/W[j]for k in prev]
        row=[ev(prim(f),xp[j])-dot(q,[ev(f,xp[i])for i in prev])for f in dfcols]
        raw.append(row+q);weights.append(W[j])
    xraw=lambda j:9+14-j
    aliases={xraw(4+i):xraw(j)for i,j in enumerate(match)}
    aa=[];bb=[];m={}
    for i,row in enumerate(raw):
        assert len(row)==i
        v=[Z]*len(aa)
        for j,k in enumerate(row):v[m[j]]+=k
        if i in aliases:
            m[i]=m[aliases[i]]
            q=aa[m[i]]+[Z]*(len(v)-len(aa[m[i]]))
            assert all((u-w).contains(0)for u,w in zip(v,q,strict=True))
            bb[m[i]]+=weights[i]
        else:
            for q in aa:
                assert any(nz(u-w)for u,w in zip(v,q+[Z]*(len(v)-len(q)),strict=True))
            m[i]=len(aa);aa.append(v);bb.append(weights[i])
    assert len(raw)==24 and len(aliases)==4 and list(map(len,aa))==list(range(20))
    ko=m[xraw(8+so.index(0))]
    kl=m[xraw(8+3)]
    assert ko>kl and nz(aa[ko][kl])
    print('literal 24→20 from four actual normalized old-column identities; every surviving row separated')
    print('actual transposed scalar-origin-to-next-reverse coefficient',aa[ko][kl].str(12))
    return aa,bb

@lru_cache(None)
def graft(t):
    G={tuple(sorted(t+((),)))}
    for i,q in enumerate(t):
        for u in graft(q):G.add(tuple(sorted(t[:i]+(u,)+t[i+1:])))
    return frozenset(G)
@lru_cache(None)
def size(t):return 1+sum(map(size,t))
@lru_cache(None)
def fac(t):return size(t)*prod(map(fac,t))
def shape(t):return '['+''.join(map(shape,t))+']'
def census(A,b):
    @lru_cache(None)
    def dotA(t):
        v=phi(t)
        return [sum((a*c for a,c in zip(row,v)),Z)for row in A]
    @lru_cache(None)
    def phi(t):return [O]*20 if not t else [prod(q)for q in zip(*map(dotA,t),strict=True)]
    lev=[()];nodes=0; fails=[]
    for n in range(1,12):
        nodes+=len(lev)
        for t in lev:
            r=fac(t)*dot(b,phi(t))-1
            if n<11:assert r.contains(0),(n,shape(t),r)
            elif nz(r):fails.append((shape(t),r))
        if n<11:lev=sorted({u for t in lev for u in graft(t)})
    assert nodes-len(lev)==1205 and len(lev)==1842 and fails
    print('independent literal size counts',nodes-len(lev),'through 10 and',len(lev),'at 11')
    t,r=fails[0]
    print('first separated size-eleven nonzero:',t,r.str(15))
    return t,r

def main():
    ys,w=mesh()
    so=(2,4,0,1,3,5,6)
    labels=(0,1,3,5)
    d=rat(F(1,2))
    assert all(nz((1-u)*(1-u-d)*(2*(1-u)-d))for u in ys)
    L,D=old(*(ys[i]for i in labels[1:]))
    G=scalar(ys,w,so,labels[-1],d)
    A,b=physical(ys,w,so,labels,L,D,G,d)
    census(A,b)
if __name__=='__main__':
    main()
