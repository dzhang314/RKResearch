"""Actual 25→20 two-horizon R5 real entrance; proofs use literal signed folds."""
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
from hashlib import sha256
from math import prod,comb
from flint import arb,arb_mat,ctx
from itertools import product
import json,os
ctx.prec=410
ROOT=Path(os.getenv('RK_RESEARCH_DIR',str(Path(__file__).resolve().parent.parent)))
SRC=ROOT/'erk11-fourteen-joint-positive-shifts'/'opening.json'
assert sha256(SRC.read_bytes()).hexdigest()=='cecfcb9f06d3b9d59cee5b6a57a41e3116fdf649b01489feb5ffd148a3b533f8'
Z,O=arb(0),arb(1)
def rat(q):
    q=F(q)
    return arb(q.numerator)/q.denominator
def dot(a,b):
    return sum((x*y for x,y in zip(a,b,strict=True)),Z)
def nz(a):return not a.contains(0)
def ev(ff,t):
    v=0*t
    for a in reversed(ff):v=v*t+a
    return v
def I(ff):return [0*ff[0]]+[x/(j+1)for j,x in enumerate(ff)]
def mul(a,b,z):
    q=[z]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):q[i+j]+=u*v
    return q
def nd(xs):
    x0=0*xs[0]
    g=[x0+1]
    for x in xs:g=mul(g,[-x,x0+1],x0)
    return g
def polys():
    def J(n):
        return [F((-1)**(n-j)*comb(n,j)*comb(n+j+1,n),comb(2*n+1,n))for j in range(n+1)]
    p,q=J(5),J(6)
    for f in [p,q]:
        assert all(sum(v/(i+j+2)for i,v in enumerate(f))==0 for j in range(len(f)-1))
    a=mul(p,[v*F(3,2)**i for i,v in enumerate(q)],F(0))
    b=mul(q,[v*F(3,2)**i for i,v in enumerate(p)],F(0))
    chord=[u-v for u,v in zip(a,b,strict=True)]
    assert chord[0]==0 and len(chord[1:])==11 and chord[-1]
    return p,q,chord[1:]
def roots():
    p,q,C=polys()
    a,b=F(443,1000),F(444,1000)
    w=ev(C,a);assert w*ev(C,b)<0
    for _ in range(327):
        m=(a+b)/2;v=ev(C,m);assert v
        if w*v>0:a,w=m,v
        else:b=m
    r=arb(rat((a+b)/2),rat((b-a)/2))
    assert nz(ev([rat(j*v) for j,v in enumerate(C) if j],r))
    m=3*r/2
    assert nz(ev(list(map(rat,p)),r))
    s=-ev(list(map(rat,q)),r)/ev(list(map(rat,p)),r)
    Q=[rat(x)+s*rat(y)for x,y in zip(q,p+[F(0)],strict=True)]
    def bracket(a,b):
        a,b=F(a,1000),F(b,1000)
        w=ev(Q,rat(a));assert (w*ev(Q,rat(b)))<0
        for _ in range(258):
            c=(a+b)/2;v=ev(Q,rat(c));assert nz(v)
            if (v*w)>0:a,w=c,v
            else:b=c
        return arb(rat((a+b)/2),rat((b-a)/2))
    aa,bb,cc,dd=[bracket(x,y)for x,y in [(73,74),(232,233),(852,853),(970,971)]]
    Y=[Z,aa,bb,r,m,cc,dd]
    assert all(x<y for x,y in zip(Y,Y[1:])) and Y[-1]<1
    # r and m are exact common-root identities by the scalar chord,
    # and are strictly separated from all four independently bisected roots.
    W=[]
    for i,y in enumerate(Y):
        Q_i=nd([v for j,v in enumerate(Y)if j!=i])
        W.append(ev(I(Q_i),O)/ev(Q_i,y))
    assert all(w>rat(F(1,100)) for w in W)
    print('original simple degree-ten two-horizon scalar contact r,m:',r.str(14),m.str(14))
    return Y,W

def old(Y,labels):
    z,a,b,r,m=[Y[i]for i in labels]
    g=r*r*(3*b-2*r)/(6*a*(b-a))
    h=r*r*(2*r-3*a)/(6*b*(b-a))
    assert nz(g) and nz(h)
    u=(-g*(-a*a/2)/h+b*b/2)/a
    L=[[],[a],[b-u,u],[r-g-h,g,h]]
    frame=arb_mat([[O,t,t*t,e]for t,e in zip([z,a,b,r],[Z,-a*a/2,u*a-b*b/2,Z],strict=True)]).inv()
    D4=[[frame[i,j]for j in range(4)]for i in range(3)]
    L.append([ev(I(v),m)for v in zip(*D4,strict=True)])
    A=list(zip([Z,r,m],[0,3,4],strict=True))
    D=[[Z]*5 for _ in range(3)]
    for i,(t,c) in enumerate(A):
        Q=nd([s for j,(s,_) in enumerate(A)if i!=j])
        for j,v in enumerate(Q):D[j][c]=v/ev(Q,t)
    assert all((ev(I(f),m)-x).contains(0)for x,f in zip(L[4]+[Z],zip(*D,strict=True),strict=True))
    T=[Y[i]for i in labels]
    B=nd([z,r,m])
    N={():([O]*5,[O])}
    for n in range(1,4):
        for w in product('LY',repeat=n):
            v,p=N[w[1:]]
            if w[0]=='L':u=[sum((x*y for x,y in zip(r,v)),Z)for r in L];q=I(p)
            else:u=[a*x for a,x in zip(T,v,strict=True)];q=[Z]+p
            N[w]=(u,q)
            p0=[dot(row,u)for row in D]+([Z]if n==3 else [])
            q=q+[Z]*(len(p0)-len(q))
            e=[x-y for x,y in zip(q,p0,strict=True)]
            if n<=2:assert all(v.contains(0)for v in e)
            else:assert all((x-e[-1]*y).contains(0)for x,y in zip(e,B,strict=True))
    print('actual old two-horizon (0,r,m) low words checked, literal I_m decoder equals raw row')
    return L,D,B

def newsc(Y,W,so,B,d):
    x=[1-y for y in Y]
    Q=nd(Y)
    Qp=[j*a for j,a in enumerate(Q)if j]
    H=[w*u*(u-d)*ev(Qp,y)for w,u,y in zip(W,x,Y,strict=True)]
    assert all(nz(t)for t in H)
    R=[1/h for h in H]
    p=so[0]
    assert nz(ev(B,Y[p])) and nz(ev(I(B),Y[p]))
    ds=[-ev(I(B),Y[p])*R[j]/R[p]for j in range(7)]
    G=[[Z]*7 for _ in range(7)]
    for i,j in enumerate(so[1:],1):
        G[i][0]=(ev(I(B),Y[j])+ds[j])/ev(B,Y[p])
    assert so[1]==0 and nz(ds[0])
    G[2][1]=rat(F(1,10))
    assert nz(ds[0]*G[2][1])
    for i,j in enumerate(so):assert (dot(G[i],[ev(B,Y[v])for v in so])-ev(I(B),Y[j])-ds[j]).contains(0)
    for j in range(6):
        assert sum((w*u*(u-d)*u**j*q for u,w,q in zip(x,W,ds,strict=True)),Z).contains(0)
    print('actual cubic carrier and origin next-primitive transmission:',ds[0].str(12),(ds[0]*G[2][1]).str(12))
    return G

@lru_cache(None)
def graft(t):
    S={tuple(sorted(t+((),)))}
    for k,u in enumerate(t):
        for v in graft(u):S.add(tuple(sorted(t[:k]+(v,)+t[k+1:])))
    return frozenset(S)
@lru_cache(None)
def size(t):return 1+sum(map(size,t))
@lru_cache(None)
def fac(t):return size(t)*prod(map(fac,t))
def notation(t):return '['+''.join(map(notation,t))+']'
def source():
    data=json.loads(SRC.read_text());theta=F(3)
    def read(row):
        num,den=row
        return ev(list(map(F,num)),theta)/ev(list(map(F,den)),theta)
    assert all(read(p)for p in data['pivots'])
    F0=[[read(x)/theta for x in row]for row in data['A']]
    DD=[[read(x)*theta**j for x in row]for j,row in enumerate(data['Pi'])]
    assert len(F0)==len(DD[0])==8 and len(DD)==5
    assert [ev(I(v),F(1))for v in zip(*DD,strict=True)]==F0[-1]+[F(0)]
    @lru_cache(None)
    def ph(t):
        if not t:return [F(1)]*8
        return [prod(sum(a*x for a,x in zip(row,ph(q)))for q in t)for row in F0]
    L=[()]
    for n in range(1,7):
        for t in L:
            q=[sum(x*y for x,y in zip(row,ph(t),strict=True))for row in DD]+[F(0)]
            p=[F(n,fac(t))*(i==n-1)-x for i,x in enumerate(q)]
            if n<=5:assert not any(p)
            else:assert p[0]==sum(p)==0
        if n<6:L=sorted({u for t in L for u in graft(t)})
    print('actual canonical forward profiles honest through 5; all 20 size-six defects in X(X-1)P3')
    return F0,DD

def physical(Y,WL,so,labels,L,D,G,d):
    nn=17
    DF0,DD0=source()
    FF=[[d*rat(c)for c in row]for row in DF0]
    DD=list(zip(*[[rat(c)/d**j for c in row]for j,row in enumerate(DD0)],strict=True))
    DR=list(zip(*D,strict=True))
    match=[10+so.index(i)for i in labels]
    A=[row+[Z]*(nn-len(row))for row in L+L]
    W=[O]*5+[-O]*5+[WL[j]for j in so]
    yc=[Y[i]for i in labels]*2+[Y[j]for j in so]
    for i,j in enumerate(so):
        t=[ev(I(r),Y[j])for r in DR]+[Z]*12
        for k in range(i):
            q=G[i][k];t[10+k]+=q
            for v,f in enumerate(DR):t[v]-=q*ev(f,Y[so[k]])
            for v,m in enumerate(match):
                if m==10+k:
                    t[v]+=q/WL[so[k]];t[v+5]-=q/WL[so[k]]
        A.append(t)
    for i,t in enumerate(A):
        assert all(x.is_zero()for x in t[i:])
        assert (sum(t,Z)-yc[i]).contains(0)
        for v,m in enumerate(match): assert (t[v+5]/W[v+5]-t[m]/W[m]).contains(0)
    raw=list(FF);weights=[Z]*8;xp=[1-x for x in yc]
    for i in range(16,-1,-1):
        pp=list(range(16,i,-1))
        q=[W[j]*A[j][i]/W[i]for j in pp]
        raw.append([ev(I(f),xp[i])-dot(q,[ev(f,xp[j])for j in pp])for f in DD]+q)
        weights.append(W[i])
    rawi=lambda j:8+16-j
    aliases={rawi(j+5):rawi(m)for j,m in enumerate(match)}
    aa=[];bb=[];mp={}
    for i,row in enumerate(raw):
        assert len(row)==i
        q=[Z]*len(aa)
        for j,v in enumerate(row):q[mp[j]]+=v
        if i in aliases:
            mp[i]=mp[aliases[i]]
            v=aa[mp[i]]+[Z]*(len(q)-len(aa[mp[i]]))
            assert all((x-y).contains(0)for x,y in zip(q,v,strict=True))
            bb[mp[i]]+=weights[i]
        else:
            assert all(any(nz(x-y)for x,y in zip(q,r+[Z]*(len(q)-len(r)),strict=True))for r in aa)
            mp[i]=len(aa);aa.append(q);bb.append(weights[i])
    assert len(raw)==25 and len(aliases)==5 and list(map(len,aa))==list(range(20))
    o,j=mp[rawi(11)],mp[rawi(12)]
    assert o>j and nz(aa[o][j])
    print('25→20 actual five negative fusions; every strict physical row separated and active origin transpose',aa[o][j].str(12))
    return aa,bb
def census(A,b):
    @lru_cache(None)
    def flow(t):
        v=phi(t)
        return [sum((a*x for a,x in zip(row,v)),Z)for row in A]
    @lru_cache(None)
    def phi(t):return [O]*20 if not t else [prod(a)for a in zip(*map(flow,t),strict=True)]
    ts=[()];counts=[];fails=[]
    for n in range(1,12):
        counts.append(len(ts))
        for t in ts:
            v=fac(t)*dot(b,phi(t))-1
            if n<=10:assert v.contains(0),(n,notation(t),v)
            elif nz(v):fails.append((notation(t),v))
        if n<11:ts=sorted({u for t in ts for u in graft(t)})
    assert sum(counts[:-1])==1205 and counts[-1]==1842 and fails
    print('independent literal 1205 through10 and 1842 at11; first strict failure',fails[0][0],fails[0][1].str(15))
def main():
    Y,W=roots()
    so=(2,0,1,3,4,5,6)
    labels=(0,1,5,3,4)
    d=rat(F(1,2))
    L,D,B=old(Y,labels)
    G=newsc(Y,W,so,B,d)
    A,b=physical(Y,W,so,labels,L,D,G,d)
    census(A,b)
if __name__=='__main__':
    main()
