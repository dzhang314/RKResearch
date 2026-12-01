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
    p,q,s=J(5),J(6),J(7)
    for f in [p,q,s]:
        assert all(sum(v/(i+j+2)for i,v in enumerate(f))==0 for j in range(len(f)-1))
    r,m=F(1,3),F(1,2)
    aa,bb=F(223,1820),F(121,4056)
    Q=[x+aa*y+bb*z for x,y,z in zip(s,q+[F(0)],p+[F(0)]*2,strict=True)]
    assert ev(Q,r)==ev(Q,m)==0
    assert all(sum(x/(i+j+2)for i,x in enumerate(Q))==0 for j in range(4))
    assert ev(Q,0)!=0 and ev(Q,1)!=0
    return Q
def roots():
    Q=polys()
    def bracket(a,b):
        a,b=F(a,1000),F(b,1000);w=ev(Q,a);assert w*ev(Q,b)<0
        for _ in range(272):
            c=(a+b)/2;v=ev(Q,c);assert v
            if v*w>0:a,w=c,v
            else:b=c
        return arb(rat((a+b)/2),rat((b-a)/2))
    a,b,c,d,e=[bracket(i,j)for i,j in [(62,63),(187,188),(691,692),(863,864),(972,973)]]
    Y=[Z,a,b,rat(F(1,3)),rat(F(1,2)),c,d,e]
    assert all(x<y for x,y in zip(Y,Y[1:])) and Y[-1]<1
    W=[]
    for i,y in enumerate(Y):
        Q_i=nd([v for j,v in enumerate(Y)if j!=i])
        W.append(ev(I(Q_i),O)/ev(Q_i,y))
    assert all(w>rat(F(1,100)) for w in W)
    print('literal r,m=1/3,1/2 on monic J7+(223/1820)J6+(121/4056)J5')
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

def newsc(Y,W,so,B,echo):
    x=[1-y for y in Y]
    Q=nd(Y[1:])
    Qp=[j*v for j,v in enumerate(Q)if j]
    R=[Z]+[1/(w*u*(u-1)*ev(Qp,y))for w,u,y in zip(W[1:],x[1:],Y[1:],strict=True)]
    assert all(nz(q)for q in R[1:])
    p=so[0]
    assert nz(ev(B,Y[p])) and nz(ev(I(B),Y[p]))
    ds=[Z]+[-ev(I(B),Y[p])*R[j]/R[p]for j in range(1,8)]
    G=[[Z]*8 for _ in range(8)]
    for i,j in enumerate(so[1:],1):
        G[i][0]=echo if j==0 else (ev(I(B),Y[j])+ds[j])/ev(B,Y[p])
    k=so.index(0)
    assert k and nz(G[k][0]*ev(B,Y[p])) and all(t[k].is_zero()for t in G)
    for i,j in enumerate(so):
        if j:assert (dot(G[i],[ev(B,Y[v])for v in so])-ev(I(B),Y[j])-ds[j]).contains(0)
    for j in range(6):
        assert sum((w*u*(u-1)*u**j*q for u,w,q in zip(x,W,ds,strict=True)),Z).contains(0)
    print('raw actual origin receives cubic at zero', (G[k][0]*ev(B,Y[p])).str(12),
          'with zero outgoing origin column; reverse raw location',k)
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
    nn=18
    DF0,DD0=source()
    FF=[[d*rat(c)for c in row]for row in DF0]
    DD=list(zip(*[[rat(c)/d**j for c in row]for j,row in enumerate(DD0)],strict=True))
    DR=list(zip(*D,strict=True))
    match=[10+so.index(i)for i in labels]
    A=[row+[Z]*(nn-len(row))for row in L+L]
    W=[O]*5+[-O]*5+[WL[j]for j in so]
    yc=[Y[i]for i in labels]*2+[Y[j]for j in so]
    for i,j in enumerate(so):
        t=[ev(I(r),Y[j])for r in DR]+[Z]*13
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
    for i in range(17,-1,-1):
        pp=list(range(17,i,-1))
        q=[W[j]*A[j][i]/W[i]for j in pp]
        raw.append([ev(I(f),xp[i])-dot(q,[ev(f,xp[j])for j in pp])for f in DD]+q)
        weights.append(W[i])
    rawi=lambda j:8+17-j
    aliases={rawi(j+5):rawi(m)for j,m in enumerate(match)}
    raw_origin=rawi(10+so.index(0))
    assert all(u.is_zero()for u in raw[raw_origin][8:])
    assert all((x-y).contains(0)for x,y in zip(raw[raw_origin][:8],raw[7]+[Z],strict=True))
    aliases[raw_origin]=7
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
    assert len(raw)==26 and len(aliases)==6 and list(map(len,aa))==list(range(20))
    assert mp[raw_origin]==7 and mp[rawi(5)]==7
    assert (bb[7]-(WL[0]-1)).contains(0)
    print('26→20 physical rows via five negative folds and one actual forward-endpoint fold')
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
    labels=(0,1,5,3,4)
    L,D,B=old(Y,labels)
    rows=[]
    for so,echo in [((2,1,0,3,4,5,6,7),F(1,7)),((2,1,3,4,5,6,7,0),F(2,7))]:
        G=newsc(Y,W,so,B,rat(echo))
        A,b=physical(Y,W,so,labels,L,D,G,O)
        rows.append((A,b))
    (A,b),(A2,b2)=rows
    assert all((u-v).contains(0)for a,q in zip(A,A2,strict=True)for u,v in zip(a,q,strict=True))
    assert all((u-v).contains(0)for u,v in zip(b,b2,strict=True))
    print('the two raw receiving-origin choices gauge-cancel after literal fold; physical entries agree')
    census(A,b)
if __name__=='__main__':
    main()
