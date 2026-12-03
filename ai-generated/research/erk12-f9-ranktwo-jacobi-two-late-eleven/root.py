"""Two exact physical scalar gates, isolated on the two-mean Jacobi chart."""
from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
from flint import arb,arb_mat,fmpq_mat
import json,os,sys
here=Path(__file__).resolve().parent
repo=Path(os.environ.get("RK_RESEARCH_DIR",str(here.parent)))
base=repo/"erk12-f9-two-mean-jacobi-causal-ingress"
if not base.exists():base=here.parent/base.name
assert sha256((base/"MANIFEST.sha256").read_bytes()).hexdigest()=="9749d942196f5a0e92902fe6cf0ab437f4abbb9fce0f8f3b073e2423561c8a3b"
for line in (base/"MANIFEST.sha256").read_text().splitlines():
    h,p=line.split();assert sha256((base/p).read_bytes()).hexdigest()==h
sys.path.insert(0,str(base))
from gate import x1,P3,Pval,ab,cb,G,zeta,v,fstar,H,K3,K,Az,Dz,c0,J,integ,tmark,intb
z=arb(0);o=arb(1)
pl=list(map(cb,P3))
lo,hi=map(F,(".21806699090058",".21806699090060"))
f0=Pval(pl,ab(lo))
assert f0*Pval(pl,ab(hi))<0
for _ in range(205):
    mid=(lo+hi)/2
    q=Pval(pl,ab(mid))
    if q*f0<0:hi=mid
    elif q<0 or q>0:lo=mid;f0=q
    else:break
x2=arb(ab((lo+hi)/2),ab((hi-lo)/2))
assert x2.rad()<ab("1e-63")
ID=((o,z),(z,o))
ZZ=(z,z)
class AD:
    __slots__=("v","d")
    def __init__(self,v,d=ZZ):
        self.v=arb(v);self.d=d
    def __add__(x,y):return AD(x.v+y.v,tuple(a+b for a,b in zip(x.d,y.d,strict=True)))
    def __neg__(x):return AD(-x.v,tuple(-u for u in x.d))
    def __sub__(x,y):return x+-y
    def __mul__(x,y):return AD(x.v*y.v,tuple(a*y.v+b*x.v for a,b in zip(x.d,y.d,strict=True)))
    def __truediv__(x,y):
        assert not y.v.contains(0)
        w=x.v/y.v
        return AD(w,tuple((a-w*b)/y.v for a,b in zip(x.d,y.d,strict=True)))
    def sqrt(x):
        assert x.v>0
        w=x.v.sqrt()
        return AD(w,tuple(a/(2*w)for a in x.d))
def geom(p,q,cv,sq):
    zero,one=cv(z),cv(o)
    two,three,four,half=map(cv,(arb(2),arb(3),arb(4),ab("1/2")))
    cc,ee,zz,t,lw=map(cv,(ab(".36"),ab(".77"),cb(zeta),ab(".8"),ab("1/8")))
    gval=cv(cb(G))
    def pw(a,n):
        w=one
        for _ in range(n):w=w*a
        return w
    def jet(xs):
        b=[one]
        for x in xs:
            w=[zero]*(len(b)+1)
            for i,a in enumerate(b):
                w[i]=w[i]-a*x; w[i+1]=w[i+1]+a
            b=w
        return b
    def intg(f):
        s=zero
        for j,a in enumerate(f):s=s+a/cv(arb(j+1))
        return s
    def ev(f,x):
        a=zero
        for v in reversed(f):a=a*x+v
        return a
    def dv(f,x):
        a=f[:];b=[zero]*(len(a)-1)
        for j in reversed(range(len(b))):
            b[j]=a[j+1]
            a[j]=a[j]+x*b[j]
        return b,a[0]
    contacts=[zero,one,half]
    xy=[cv(x1),cv(x2)]
    S0=jet(contacts+xy+[ee,q,cc,p])
    g=[]
    for j in range(3):
        f=[zero]*j+S0;y,k=dv(f,zz)
        g.append((intg(f),intg(y)+gval*k))
    c,b,a=g
    m=b[1]*c[0]-b[0]*c[1]
    p1=(a[1]*c[0]-a[0]*c[1])/m
    p0=(b[0]*a[1]-b[1]*a[0])/m
    disc=p1*p1-four*p0
    sr=sq(disc)
    X=xy+[(p1-sr)/two,(p1+sr)/two,ee,q,cc,p]
    g=[intg(jet(contacts+X[:i]+X[i+1:]))for i in range(8)]
    d=[ev(jet(contacts+X[:i]+X[i+1:]),x)for i,x in enumerate(X)]
    W=[u/v for u,v in zip(g,d,strict=True)]+[lw]
    leg=[(x-zz)/v for x,v in zip(X,d,strict=True)]
    T=[one-x for x in X]+[zero]
    c,a=T[6:8]
    n0=W[7]*a*a/(two*t*leg[7])
    nu=[n0*f for f in leg]+[zero]
    R0=(cc-zz)*g[7]*a*a*a-(p-zz)*g[6]*c*c*(three*a-two*c)
    b0=two*t*a/three
    phi=[[l*x-y for l,x,y in zip(W,T,nu,strict=True)],
         [l*x*x/two-t*y for l,x,y in zip(W,T,nu,strict=True)],
         [l*x*x*x/three-b0*y for l,x,y in zip(W,T,nu,strict=True)]]
    def upper(j):
        if j<=5:
            u=(phi[2][j]-a*phi[1][j])/(c*(c-a))
            v=(phi[2][j]-c*phi[1][j])/(a*(a-c))
        elif j==6:u,v=zero,phi[1][j]/a
        else:u,v=zero,zero
        return u*pw(c,3)+v*pw(a,3),u*nu[6]/W[6]+v*nu[7]/W[7]
    Def=[]
    Nb=[]
    for j in range(5,8):
        x,y=upper(j)
        Def.append((x-W[j]*pw(T[j],4)/four)/nu[j])
        Nb.append(y/nu[j])
    def interp(vals,xx,point):
        s=zero
        for i,a in enumerate(vals):
            r=a
            for j,x in enumerate(xx):
                if i!=j:r=r*(point-x)/(xx[i]-x)
            s=s+r
        return s
    targetQ=[W[j]*pw(T[j],4)/four+nu[j]*interp(Def,T[5:8],T[j])for j in range(8)]+[zero]
    targetN=[nu[j]*interp(Nb,T[5:8],T[j])for j in range(8)]+[zero]
    oldQ,oldN=upper(4)
    A5=W[5]*T[5]*(T[5]-c)*(T[5]-a)
    B5=nu[5]-W[5]*interp([nu[6]/W[6],nu[7]/W[7],zero],[c,a,zero],T[5])
    R1=A5*(targetN[4]-oldN)-B5*(targetQ[4]-oldQ)
    return [R0,R1],(X,T,W,nu,phi,targetQ,targetN,b0,m,disc,A5)
def run(c):
    return geom(AD(c[0],ID[0]),AD(c[1],ID[1]),AD,lambda x:x.sqrt())
def contract(verbose=True):
    center=[ab(a)for a in json.loads((here/"root.json").read_text())]
    rad=ab("1e-53")
    box=[arb(x,rad)for x in center]
    Fc,_=run(center); Fb,_=run(box)
    MB=fmpq_mat([[q.mid().fmpq()for q in r.d]for r in Fc]).inv()
    def app(i,x):return sum((arb(MB[i,j])*a for j,a in enumerate(x)),z)
    diff=[abs(app(i,[r.v for r in Fc]))for i in range(2)]
    dn=[sum((abs(ID[i][j]-app(i,[r.d[j]for r in Fb]))for j in range(2)),z)for i in range(2)]
    assert max(diff)<ab("1e-56")and max(dn)<ab("1e-13"),(diff,dn)
    assert all(x+rad*y<rad for x,y in zip(diff,dn,strict=True))
    assert all(x.v.contains(0)for x in Fb)
    _,data=geom(*box,arb,lambda x:x.sqrt())
    X,T,W,nu,phi,tQ,tN,b0,den,disk,A5=data
    assert disk>ab(".71") and abs(den)>ab("2e-9")
    full=[z,o,ab("1/2"),cb(zeta),*X]
    assert all(abs(a-b)>ab(".044")for i,a in enumerate(full)for b in full[:i])
    assert min(abs(a)for a in W[:8])>ab(".12")
    assert abs(A5)>ab("1e-5")
    if verbose:
        print("Two original causal scalar equations: rigorous real contraction on radius 1e-53")
        print("Centre correction < 1e-56, derivative infinity norm < 1e-13; guarded clean separation > .044")
    return data
if __name__=="__main__":contract()
