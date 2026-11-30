"""Independent leaf-graft replay of the actual late echo through 1,205 shapes."""
from pathlib import Path
from functools import lru_cache
from math import prod
import gzip,json,hashlib
import sympy as s
from echo import F,FP,FQ,alg,Q
@lru_cache(None)
def n(t):return 1+sum(map(n,t))
def grow(t):
    yield tuple(sorted(t+((),)))
    for i,u in enumerate(t):
        for v in grow(u):yield tuple(sorted(t[:i]+(v,)+t[i+1:]))
def trees(m):
    r=[()]
    for i in range(m):
        yield from r
        if i+1<m:r=sorted({u for t in r for u in grow(t)})
def dot(a,b):return sum(u*v for u,v in zip(a,b,strict=True))
def run():
    data=gzip.decompress(Path(__file__).with_name('literal.json.gz').read_bytes())
    d=json.loads(data); V=list(map(Q,d['V']));alg.MOD=FP([FQ(str(x))for x in V])
    P=[Q(4)]
    for j in range(1,4):
        P.append(-sum(V[4-i]*P[j-i]for i in range(1,j))-j*V[4-j])
    def co(a):return [Q(str(F(a).a[i]))for i in range(4)]
    tr=lambda a:dot(co(a),P)
    X=F([0,1])
    A=[list(map(Q,r))for r in d['A']]
    c,p,b,nu,e,late=(list(map(Q,d[t]))for t in ('c','p','b','nu','ea','late'))
    az,ex=(list(map(F,d[t]))for t in ('AZ','ex'))
    bz,pz,nuz,latez,eaz=(F(d[t])for t in ('bZ','pZ','nuz','latez','eaz'))
    bt,spl,fac,el=(Q(d[t])for t in ('bt','split','factor','eal'))
    assert len(A)==14 and all(len(x)==i for i,x in enumerate(A))
    assert [sum(x)+(tr(ex[i-11])if i>=11 else 0)for i,x in enumerate(A)]==c
    assert len(az)==11 and len(ex)==3 and sum(az)==X
    E=c[7];assert E==Q(1,2) and sum(late)+tr(latez)==E and late[11]==1
    assert sum(e)+el+tr(eaz)==1
    pe=(1-E)*spl
    assert [u*(1-x)for u,x in zip(b,c,strict=True)]==p and bz*(1-X)==pz
    assert bt and spl and b[7]-spl and pe
    bbase=[u-(spl if i==7 else 0)for i,u in enumerate(b)]
    pbase=[u-(pe if i==7 else 0)for i,u in enumerate(p)]
    def adj(w,wz):
        return [sum(w[i]*A[i][j]for i in range(j+1,14))+(tr(wz*az[j])if j<11 else 0)for j in range(14)],sum(u*v for u,v in zip(ex,w[11:],strict=True))
    u,uz=adj(bbase,bz)
    assert [v+spl*z+bt*k for v,z,k in zip(u,late,e,strict=True)]==pbase
    assert uz+latez*spl+eaz*bt==pz and el*bt==pe
    g=[u*(x-E)for u,x in zip(nu,c,strict=True)];gz=nuz*(X-E)
    assert adj(g,gz)==([Q(0)]*14,F(0))
    h,hz=adj([u*x for u,x in zip(g,c,strict=True)],gz*X)
    v,vz=adj(nu,nuz)
    assert [u-(A[7][i]if i<7 else 0)for i,u in enumerate(late)]==[fac*u for u in v] and latez==vz*fac
    V0={};counts=[0]*5;rr=[];r8=None;r11=None;bad=None
    for t in trees(12):
        k=n(t);flat=all(n(u)<=6 for u in t)
        if k==12 and not flat:continue
        f=[prod(V0[u][0][i]for u in t)for i in range(14)]
        z=prod((V0[u][1]for u in t),start=F(1))
        l=prod(V0[u][2]for u in t);ee=prod(V0[u][3]for u in t)
        sp=dot(pbase,f)+tr(pz*z)+pe*l
        bo=dot(bbase,f)+tr(bz*z)+spl*l+bt*ee
        delta=l-f[7]-fac*(dot(nu,f)+tr(nuz*z))
        if k<=10:assert not delta;counts[0]+=1
        if k<=7:
            assert dot(h,f)+tr(hz*z)==0 and sp==Q(1,k*(k+1));counts[1]+=1
        if k<=8:assert bo==Q(1,k);counts[2]+=1;rr.append(f+co(z)+[l])
        if k==8 and r8 is None and l!=f[7]:r8=(t,l-f[7])
        if k==8 and bad is None and sp!=Q(1,72):bad=sp-Q(1,72)
        if k==11 and r11 is None and delta:r11=(t,delta)
        if flat:
            if k<=11:assert sp==Q(1,k*(k+1));counts[3]+=1
            assert bo==Q(1,k);counts[4]+=1
        if k>10:continue
        V0[t]=([k*(sum(v*f[j]for j,v in enumerate(a))+(tr(ex[i-11]*z)if i>=11 else 0))for i,a in enumerate(A)],
               k*sum(v*u for v,u in zip(az,f[:11],strict=True)),
               k*(dot(late,f)+tr(latez*z)),k*(dot(e,f)+tr(eaz*z)+el*l))
        if k<=6:assert V0[t][2]==V0[t][0][7]==E**k and V0[t][3]==1
    assert counts==[1205,85,200,912,1653] and r8
    mx=s.Matrix(rr)
    rank=mx.rank();assert rank==mx[:,:-1].rank()
    print('Independent literal counts echoV10,p7,b8,p-flat11,b-flat12:',*counts,
          '; actual V8 rank with and without late column:',rank,flush=True)
    print('First actual same-clock grade-eight difference',r8[0],float(r8[1]),'; p8 failure',None if bad is None else float(bad))
    print('Echo V11 failure:',None if r11 is None else (r11[0],float(r11[1])))
    print('Literal raw SHA-256',hashlib.sha256(data).hexdigest())
if __name__=='__main__':run()
