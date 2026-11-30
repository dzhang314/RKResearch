"""Independent original tap replay on the exact oriented algebraic literal."""
import gzip,json,hashlib
from pathlib import Path
from functools import lru_cache
from math import prod
from rankone import F,FP,FQ,alg,Q

@lru_cache(None)
def n(t):return 1+sum(map(n,t))
def graft(t):
    yield tuple(sorted(t+((),)))
    for i,v in enumerate(t):
        for u in graft(v):yield tuple(sorted(t[:i]+(u,)+t[i+1:]))
def roots(m):
    a=[()]
    for j in range(m):
        yield from a
        if j+1<m:a=sorted({v for u in a for v in graft(u)})
def dot(u,v):return sum(a*b for a,b in zip(u,v,strict=True))
def ev(p,x):
    z=x*0
    for c in p[::-1]:z=x*z+c
    return z
def run():
    data=gzip.decompress(Path(__file__).with_name('literal.json.gz').read_bytes())
    d=json.loads(data);V=list(map(Q,d['V']));alg.MOD=FP([FQ(str(v))for v in V])
    pow0=[3,-V[-2],V[-2]**2-2*V[-3]]
    tr=lambda a:sum(Q(str(F(a).a[j]))*pow0[j]for j in range(3))
    A=[list(map(Q,a))for a in d['A']]
    c,p,b,e,s0,s7=(list(map(Q,d[u]))for u in ('c','p','b','EA','S','s7'))
    pz,bz,ez,sz,s7z=(F(d[u])for u in ('pZ','bZ','EAZ','SZ','s7z'))
    az,ex=(list(map(F,d[u]))for u in ('AZ','ex'))
    a=F([0,1]);bt=Q(d['bt'])
    assert len(A)==16 and all(len(t)==i for i,t in enumerate(A)) and len(az)==11 and len(ex)==5
    assert [sum(r)+(tr(ex[i-11])if i>=11 else 0)for i,r in enumerate(A)]==c
    assert sum(az)==a and sum(e)+tr(ez)==1
    assert [w*(1-t)for w,t in zip(b,c,strict=True)]==p and bz*(1-a)==pz
    assert [sum(b[i]*A[i][j]for i in range(j+1,16))+(tr(bz*az[j])if j<11 else 0)+bt*e[j]
            for j in range(16)]==p
    assert sum(w*u for w,u in zip(ex,b[11:],strict=True))+ez*bt==pz
    assert all(p[i]and b[i]for i in [0,7,*range(8,16)]) and not any(p[1:7])and not any(b[1:7])
    assert bt
    hp=list(map(Q,d['h']));R=list(map(Q,d['F0']))
    x,y=c[8:10]
    u0=1/ev(R,x);u1=1/ev(R,y)
    assert u0!=u1
    P={};counts=[0]*6;d1=d2=None;g8=0
    target=tuple(sorted(((((),)*6),(),(),())))
    for t in roots(12):
        k=n(t);flat=all(n(u)<=6 for u in t)
        if k==12 and not flat and t!=(target,):continue
        f=[prod(P[u][0][i]for u in t)for i in range(16)]
        g=prod((P[u][1]for u in t),start=F(1));h=prod(P[u][2]for u in t)
        if k<=9:assert not(dot(s0,f)+tr(sz*g));counts[2]+=1
        if k<=8:assert not(dot(s0,[u*v for u,v in zip(f,c,strict=True)])+tr(sz*a*g));counts[3]+=1
        if k<=10:assert dot(p,f)+tr(pz*g)==Q(1,k*(k+1));counts[0]+=1
        if k<=11:assert dot(b,f)+tr(bz*g)+bt*h==Q(1,k);counts[1]+=1
        if flat:
            if k<=11:assert dot(p,f)+tr(pz*g)==Q(1,k*(k+1));counts[4]+=1
            assert dot(b,f)+tr(bz*g)+bt*h==Q(1,k);counts[5]+=1
        if k<=7:assert not(dot(s7,f)+tr(s7z*g))
        if k==8:g8+=bool(dot(s7,f)+tr(s7z*g))
        if t==target:d1=dot(p,f)+tr(pz*g)-Q(1,132)
        if t==(target,):d2=dot(b,f)+tr(bz*g)+bt*h-Q(1,12)
        if k>10 and t!=target:continue
        z0=[k*(sum(u*f[j]for j,u in enumerate(r))+(tr(ex[i-11]*g)if i>=11 else 0))
            for i,r in enumerate(A)]
        z1=k*sum(u*v for u,v in zip(az,f[:11],strict=True))
        z2=k*(dot(e,f)+tr(ez*g))
        P[t]=(z0,z1,z2)
        if k<=6:
            tx=(z0[8]-x**k)/ev(hp,x);ty=(z0[9]-y**k)/ev(hp,y)
            f1=(tx-ty)/(u0-u1);f0=tx-f1*u0
            assert all(z0[i]==c[i]**k+ev(hp,c[i])*(f0+f1/ev(R,c[i]))for i in range(8,16))
            assert z0[7]==c[7]**k and z1==a**k+ev(hp,a)*(f0+F(f1)/ev(R,a)) and z2==1
            if k<=5:assert not f0 and not f1
    assert counts==[1205,3047,486,200,912,1653]
    assert d1 and d2==11*d1 and g8
    print('Independent leaf-graft literal counts p10,b11,S9,SC8,p-flat11,b-flat12:',*counts)
    print('Strict 20 rows, literal bA=p, actual H/Hpoly, genuine V7/V8 separation and p11/b12 failure.')
    print('Literal SHA-256',hashlib.sha256(data).hexdigest())
if __name__=='__main__':run()
