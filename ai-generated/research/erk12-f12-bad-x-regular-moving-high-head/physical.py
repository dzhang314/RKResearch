"""Reconstruct the original strict 12-row source at the certified real solution."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import prod
from pathlib import Path
from hashlib import sha256
import json,os
from flint import arb
from bound import solve,nz
def pad(q,n):return list(q)+[0]*(n-len(q))
def plus(p,q):
    n=max(len(p),len(q));return [a+b for a,b in zip(pad(p,n),pad(q,n),strict=True)]
def sc(p,c):return [q*c for q in p]
def mul(a,b):
    out=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):out[i+j]+=x*y
    return out
def v(p,x):
    s=0
    for q in reversed(p):s=s*x+q
    return s
def J(p,x):return x*v([q*F(1,i+1) if isinstance(q,(F,int)) else q/(i+1) for i,q in enumerate(p)],x)
def diff(p):return [(i+1)*x for i,x in enumerate(p[1:])]
def ev(D,x):return [v(p,x)for p in zip(*D,strict=True)]
def integr(D,x):return [J(p,x)for p in zip(*D,strict=True)]
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def uplift(D,p,q):
    return [plus(r,sc(q,y)) for r,y in zip([*D,*([[]]*(len(p)-len(D)))],p,strict=True)]
def ball(a):return arb(a.numerator)/a.denominator if isinstance(a,F) else arb(a)
def cc(v):v=ball(v);assert 0 in v and v.rad()<arb("1e-55"),v
def nz2(x):return 0 not in ball(x)
def eq(a,b):
    for x,y in zip(a,b,strict=True):cc(x-y)
def rnk(A): # rational exact
    B=[list(r)for r in A];i=0
    for j in range(len(B[0])):
        k=next((k for k in range(i,len(B))if B[k][j]),None)
        if k is None:continue
        B[i],B[k]=B[k],B[i]
        for k in range(i+1,len(B)):
            f=B[k][j]/B[i][j];B[k]=[v0-f*w for v0,w in zip(B[k],B[i],strict=True)]
        i+=1
    return i
def graft(n):
    def app(t):
        yield tuple(sorted(t+((),)))
        for k,c in enumerate(t):
            for s in app(c):yield tuple(sorted(t[:k]+(s,)+t[k+1:]))
    L=[[],[()]]
    for k in range(2,n+1):L.append(sorted({t for s in L[-1]for t in app(s)}))
    return L
def multisets(n):
    db=[(1,())];L=[[],[()]]
    def gen(k,i):
        if not k:yield ();return
        for j in range(i,len(db)):
            n,t=db[j]
            if n>k:break
            for rest in gen(k-n,j):yield (t,)+rest
    for k in range(2,n+1):
        ts=list(gen(k-1,0));L.append(ts);db.extend((k,t)for t in ts)
    return L
@lru_cache(None)
def size(t):return 1+sum(size(c)for c in t)
@lru_cache(None)
def dens(t):return size(t)*prod(dens(c)for c in t)
def phi(A):
    @lru_cache(None)
    def f(t):
        ch=[f(u)for u in t]
        return [prod(dot(a,w) for w in ch)for a in A]
    return f
def old8():
    r=Path(os.environ.get("RK_RESEARCH_DIR","/tmp/rk-moving/ai-generated/research"))
    b=(r/"erk11-fourteen-joint-positive-shifts/opening.json").read_bytes()
    assert sha256(b).hexdigest()=="cecfcb9f06d3b9d59cee5b6a57a41e3116fdf649b01489feb5ffd148a3b533f8"
    raw=json.loads(b); t=F(17,5)
    def coeff(a):
        n,d=[v(list(map(F,p)),t)for p in a];assert d
        return n/d
    assert all(coeff(e) for e in raw["pivots"])
    A=[[coeff(e)/t for e in row]for row in raw['A']];D=[[t**j*coeff(e)for e in p]for j,p in enumerate(raw['Pi'])]
    assert len(A)==len(D[0])==8 and len(D)==5
    assert [len(a)for a in A]==list(range(8))
    ff=(12*t*t-45*t+40)/(15*(t-2)**2);u=t*ff;beta=2/t
    assert u not in [0,2]
    w=u**3*(3*u*u-15*u+20)/16
    Lam=lambda p:v(p,ff)-w*v(p,beta)
    qs=[F(0),F(0),F(1),F(-2),F(1)];ls=[Lam(diff([F(0)]*i+qs))for i in range(3)]
    ea=phi(A); hs=[]
    for n,ts in enumerate(graft(6)):
        for tr in ts:
            value=ea(tr);g=F(n,dens(tr));q=plus([F(0)]*(n-1)+[g],sc([dot(p,value)for p in D],-1))
            if n<=5:assert not any(q)
            else:assert (v(q,0),v(q,1),Lam(q))==(0,0,0);hs.append(q)
    assert rnk(hs)==3
    assert ev(D,0)==[1]+[0]*7 and ev(D,1)==[0]*7+[1] and integr(D,1)==A[7]+[0]
    return [[ball(q)for q in a]for a in A],[[ball(q)for q in a]for a in D],list(map(ball,ls))
def build():
    (rho,x,y,h,sigma),data=solve()
    A,D,ls=old8();d=sigma*ls[0]-ls[1];nz(d)
    a2=(sigma*ls[1]-ls[2])/d;nz(a2-sigma)
    Q=[arb(0),arb(0),arb(1),arb(-2),arb(1)]
    P=diff(mul(mul(Q,[-sigma,arb(1)]),[-a2,arb(1)]))
    A.append(integr(D,sigma));q9=[-t for t in ev(D,sigma)]+[arb(1)]
    D=uplift(D,sc(P,1/nz(v(P,sigma))),q9)
    qx=[-t for t in ev(D,x)]+[arb(1),arb(0)]
    qy=[-t for t in ev(D,y)]+[arb(0),arb(1)]
    A.extend([integr(D,x), plus(integr(D,y),sc(qx[:-1],data["tap"]))])
    D=uplift(uplift(D,data["Px"],qx),data["Py"],qy)
    A=[sc(a,rho)for a in A];D=[sc(p,1/rho**j)for j,p in enumerate(D)]
    qh=[-t for t in ev(D,h)]+[arb(1)]
    A.append(plus(integr(D,h),plus(sc(qx,data['hx']),sc(qy,data['hy']))))
    K5=data['K5'];D=uplift(D,sc(K5,1/nz(v(K5,h))),qh)
    Q1=[pad(qx,12),pad(qy,12),qh];ids=[0,7,8,9,10,11];old=data['old']
    assert [len(a)for a in A]==list(range(12))
    assert all(any(nz2(x-y) for x,y in zip(pad(a,12),pad(b,12),strict=True))for a,b in combinations(A,2))
    for i,xx in zip(ids,old,strict=True):
        eq(ev(D,xx),[arb(k==i)for k in range(12)])
        row=integr(D,xx)
        l=[xx*v(data[n],xx)for n in ('Lx','Ly','Lh')]
        for j in range(12):cc(row[j]-pad(A[i],12)[j]-dot(l,[q[j]for q in Q1]))
        cc(sum(A[i])-xx)
    nz(J(K5,h));nz(v(K5,h))
    print("Rational theta=17/5 opening has exact dense order-five identities and true rank-three sixth source.")
    print("12 distinct strict rows, six literal evaluations, all six original integral-row identities.")
    return A,D,Q1,ids,old
def check(A,D,Q,ids,old,trees):
    ea=phi(A);six=[];seven=[]
    for n,ts in enumerate(trees):
        for tr in ts:
            vec=ea(tr);g=ball(F(n,dens(tr)))
            s=[dot(q,vec)for q in Q]
            if n<=6:
                eq([dot(row,vec)for row in D],[g if i+1==n else 0 for i in range(6)])
                eq([vec[i]for i in ids],[g*y**(n-1)for y in old]);cc(s[-1])
                if n<=5:
                    for t in s:cc(t)
                else:six.append(s[:2])
            if n==7 and all(size(c)<=5 for c in tr):seven.append(s)
    assert any(nz2(a[0]*b[1]-a[1]*b[0])for a,b in combinations(six,2))
    assert any(nz2(v[-1])for v in seven)
    assert sum(map(len,trees))==85
if __name__=='__main__':
    S=build()
    for name,fn in [('leaf graft',graft),('multiset',multisets)]:check(*S,fn(7));print(name,": 85 original profiles, independent low responses and a true high onset")
