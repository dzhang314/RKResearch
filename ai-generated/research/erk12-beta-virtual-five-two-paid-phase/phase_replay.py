"""Independent leaf-graft/raw-tap verifier of the exact emitted structured literal."""
from phase import F,L,FP,FQ,alg,Q,POLE,E,P0,HP,PF
from pathlib import Path
from functools import lru_cache
from math import prod
import gzip,hashlib,json

@lru_cache(None)
def deg(t):return 1+sum(map(deg,t))
def graft(t):
    yield tuple(sorted(t+((),)))
    for i,u in enumerate(t):
        for v in graft(u):yield tuple(sorted(t[:i]+(v,)+t[i+1:]))
def catalog(n):
    ans=[];v=[()]
    for i in range(n):
        ans+=v
        if i+1<n:v=sorted({u for t in v for u in graft(t)})
    return ans
def pe(f,x):
    a=x*0
    for u in f[::-1]:a=x*a+u
    return a
def dot(u,v):return sum(a*b for a,b in zip(u,v,strict=True))

def main():
    S=gzip.decompress(Path(__file__).with_name('literal.json.gz').read_bytes())
    d=json.loads(S)
    C=d['cubic'];alg.MOD=FP([FQ(v,C[-1])for v in C])
    L.V=list(map(F,d['V']))
    # Use the literal characteristic polynomial and Newton sum trace,
    # not the builder's quadrature or target equations.
    p0=L.V[::-1];s0=[F(5)]
    for i in range(1,5):
        s0.append(-sum(s0[j]*p0[i-j]for j in range(1,i))-i*p0[i])
    tr=lambda z:dot(L(z).a,s0)
    A=[list(map(F,a))for a in d['A']]
    p,b,c=(list(map(F,d[k]))for k in ('p','b','c'))
    AZ=list(map(L,d['az']));pZ,bZ=map(L,[d['pz'],d['bz']])
    AC=list(map(F,d['endpoint']));ACZ=L(d['endpoint_z']);q=F(d['b20'])
    X=L([0,1])
    assert len(A)==len(p)==len(b)==len(c)==14 and len(AZ)==11 and len(AC)==14
    assert all(len(a)==i for i,a in enumerate(A)) and not any(A[-1][11:])
    assert all(p[i]and b[i]for i in [0,6,7,8]+list(range(10,14)))
    assert all(not p[i]and not b[i]for i in [1,2,3,4,5,9])
    assert q==Q(1,42)
    assert [sum(a,F(0))for a in A]==c
    assert sum(AZ,L(0))==X and sum(AC,F(0))+tr(ACZ)==1
    assert [u*(1-v)for u,v in zip(b,c,strict=True)]==p and (1-X)*bZ==pZ
    adj=[sum(b[i]*A[i][j]for i in range(j+1,14))+(tr(bZ*AZ[j])if j<11 else 0)+q*AC[j]for j in range(14)]
    assert adj==p and ACZ*q==pZ
    nodes=lambda j:[x**j for x in c]
    for j in range(12):assert dot(b,nodes(j))+tr(bZ*powZ(X,j))+q==Q(1,j+1)
    for j in range(11):assert dot(p,nodes(j))+tr(pZ*powZ(X,j))==Q(1,(j+1)*(j+2))
    U=list(map(Q,['-1/2','-1','1/2']))
    assert p[6:9]==PF
    HF=[F(0)]*6+[F((E-POLE)*u)for u in U]+[pe(HP,x)for x in c[9:]]
    KF=[F(0)]*6+list(map(F,U))+[pe(HP,x)/(x-POLE)for x in c[9:]]
    HK=pe(HP,X);KK=HK/(X-POLE)
    assert all((x-POLE)*v==w for x,v,w in zip(c,KF,HF,strict=True))
    roots=catalog(12)
    D={};P={}
    for t in roots:
        j=deg(t)
        if j>8:break
        fa=[prod(P[u][0][i]for u in t)for i in range(14)]
        za=prod((P[u][1]for u in t),start=L(1))
        ea=prod((P[u][2]for u in t),start=F(1))
        D[t]=(fa,za,ea)
        ua=[j*sum(x*fa[k]for k,x in enumerate(a))for a in A]
        uz=j*sum((v*u for v,u in zip(AZ,fa[:11],strict=True)), L(0))
        ue=j*(dot(AC,fa)+tr(ACZ*za))
        P[t]=(ua,uz,ue)
        if j<=5:
            # Use actual raw family slope and first-dead primitive,
            # rather than trusting eta/xi supplied by a decoder.
            ux=ua[9]-c[9]**j
            sl=2*(ua[8]-F(E)**j)
            aa=(ux/KF[9]-sl)/(c[9]-E)
            bb=sl-(E-POLE)*aa
            assert all(ua[i]==c[i]**j+aa*HF[i]+bb*KF[i]for i in range(6,14))
            assert uz==powZ(X,j)+HK*aa+KK*bb and ue==1
            if j<=4:assert not aa and not bb
    fx=lambda q,w,e=0:dot(b,q)+tr(bZ*w)+F(1)*Q(1,42)*e
    ff=lambda q,w:dot(p,q)+tr(pZ*w)
    pflat,bflat,pfull,bfull=0,0,0,0
    for t in roots:
        j=deg(t)
        if j<=7:
            assert fx(*D[t])==Q(1,j);bfull+=1
        if j<=6:
            assert ff(*D[t][:2])==Q(1,j*(j+1));pfull+=1
        if all(deg(u)<=5 for u in t):
            vals=[prod(P[u][0][i]for u in t)for i in range(14)]
            zz=prod((P[u][1]for u in t),start=L(1))
            ee=prod((P[u][2]for u in t),start=F(1))
            assert fx(vals,zz,ee)==Q(1,j);bflat+=1
            if j<=11:
                assert ff(vals,zz)==Q(1,j*(j+1));pflat+=1
    t=((((),)*5),)
    defect=ff(*D[t][:2])-Q(1,56)
    ord=fx(*D[(t,)])-Q(1,8)
    assert defect and ord==7*defect
    assert (pfull,bfull,pflat,bflat)==(37,85,572,913)
    print('Literal raw rooted replay:',pfull,'shifted through size 6,',bfull,'ordinary through size 7,',bflat,'ordinary flats through 12,',pflat,'shifted flats through 11.')
    print('Actual bA=p, both scalar budgets, all literal grade-six H/K reads, nonflat size-7/8 failures.')
    print('Raw literal SHA-256',hashlib.sha256(S).hexdigest())
def powZ(a,n):
    x=L(1)
    for j in range(n):x*=a
    return x

if __name__=='__main__':main()
