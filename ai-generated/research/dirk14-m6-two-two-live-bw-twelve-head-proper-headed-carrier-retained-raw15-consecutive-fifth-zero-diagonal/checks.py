"""Raw15 direct fifth-diagonal reduction, including the genuine zero head ratio."""
from pathlib import Path
from hashlib import sha256
from math import prod
from functools import reduce
import os,sys,json
from flint import fmpz_poly,fmpq_poly
here=Path(__file__).resolve().parent
roots=[Path(r) for r in os.environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(os.pathsep)]
name,digest=next(r for r in (here/"PINNED.tsv").read_text().splitlines()
                 if "-consecutive-zero-fifth-diagonal-exclusion\t" in r).split("\t")
src=next(r/name for r in roots if (r/name/"SHA256SUMS").is_file() and
         sha256((r/name/"SHA256SUMS").read_bytes()).hexdigest()==digest)
sys.path.insert(0,str(src))
from scalar import (x,w,y,u,a0,k,mu,q2,d0,slope,Q,I,E,mul,sn,hull,ip,sc,su,add,quo,
                    cle,ex,sat,mp,zcoef,C,A,W,Z,direct,main_identities,quadratic,wu)
from algebra import primitive,prem,res2
p3,p4,L,D,G,Wf=main_identities()
p5=mul(p4,sn(u));J5=I(p5);alpha=[a0,k]
delta=w*(u-y)/(1+w)
N=w*E(p4,u)-E(L,u)
s0=(Q(1),x,u)
B0=(-E(L,1),-E(L,x),N)
chi=ip(s0,[-E(J5,s)/b for s,b in zip(s0,B0)])
# The actual third is the carrier. d0=5*x^2-14*x+5 is NOT a guard.
g=A*(A-1)*(A+1)*(A-2)*(2*A-1)*W*(W+1)
for a in (q2,N,u,u-1,u-x,u-y,slope):g*=mp(a.a)*mp(a.b)
def strip(P0):
    p,d=cle(P0)
    return primitive(sat(p,g*d))
Kraw=quo(add(sc(mul(mul(sn(u+delta),sn(y)),quo(G,sn(x))),N),
              sc(mul(sn(1),Wf),delta**2*(1+w)*u*(u-y))),hull((0,0,1,u)))
K=primitive(ex(strip(Kraw),5*A*A-14*A+5))
assert K.degrees()==(2,4,10)
c=sc(mul(sn(1),sn(x)),delta**2*u*(u-y)/N)
gam=1+mu+w*k
f=mul(alpha,su(sn(u+delta),D))
M=su(add(f,c),sc(chi,gam))
if direct:
    Q0=su(su(mul(add(sn(u+delta),sc(alpha,1+w)),I(p4)),mul(mul(alpha,sn(y)),L)),sc(J5,gam))
else:
    Q0=su(add(mul(f,L),sc(mul(mul(add(sn(u+delta),sc(alpha,1+w)),hull((0,))),p4),mu)),sc(J5,gam))
m,q=strip(M),strip(quo(Q0,hull((0,0,0))))
HH=su(mul(L,M),Q0)
VV=su(mul(J5,M),mul(chi,Q0))
if direct:
    SS4=su(mul(I(p4),M),mul(alpha,Q0))
    UU=su(mul(mul(p5,M),su(mul(sn(y),HH),sc(SS4,1+w))),mul(VV,su(HH,mul(sc(p4,w),M))))
else:
    UU=su(mul(mul(p5,M),su(mul(D,HH),mul(G,M))),mul(VV,su(HH,mul(sc(p4,w),M))))
assert strip(quo(UU,hull((0,0,0,0,1,1,x,x,u,u))))==K*K
assert strip(VV).gcd(K)==K
assert strip(add(mul(D,J5),mul(chi,Wf))).gcd(K)==K
assert not g.gcd(5*A*A-14*A+5).total_degree()
print("Universal raw15 fifth clock: exact square K*^2, without assuming a nonzero carrier ratio at raw15.")
ks=[zcoef(K,i) for i in range(3)]
rr=[primitive(sat(prem(p,K),g)) for p in (m,q)]
r0,r1=zcoef(rr[0],0),zcoef(rr[0],1)
s0,s1=zcoef(rr[1],0),zcoef(rr[1],1)
Norm=[primitive(sat(res2(p,r,0),g)) for p,r in ((K,m),(K,q),(m,q))]
J=primitive(reduce(lambda a,b:a.gcd(b),Norm))
assert [p.degrees() for p in Norm]==[(0,16,34),(0,13,28),(0,16,34)]
assert J.degrees()==(0,9,18)
PB=su(mul(D,p5),mul(chi,su(L,sc(p4,w))))
ev,evden=cle(add(J5,PB))
E0=primitive(sat(ev,g*evden*cle(hull((0,1,x,y,u)))[0]))
Z1=C.constant(1)
def raw_at(F,U,V):
    n=F.degrees()[0]
    if not direct:
        return sum(zcoef(F,j)*(-U)**j*V**(n-j) for j in range(n+1))
    # Exact homogeneous Horner, avoiding evaluation after a division.
    a=zcoef(F,n);p=V
    for j in range(n-1,-1,-1):
        a=-U*a+zcoef(F,j)*p
        p*=V
    return a
for (u0,u1),shape in zip(((r0,r1),(s0,s1)),((0,21,44),(0,22,46))):
    v=primitive(sat(raw_at(E0,u0,u1),g*u1))
    assert v.degrees()==shape
    qv,rem=divmod(v,J)
    assert rem.is_zero() and qv
print("The lone nonzero-diagonal projection has bidegree (18,9); either nonzero affine recovery slope forces E divisible by it.")

Nd,Dd=cle(D)
nd0,nd1=zcoef(Nd,0),zcoef(Nd,1)
def firstaffine(F):return primitive(sat(raw_at(F,nd0,nd1),g*Dd))
zp=[firstaffine(h) for h in (K,m,q,cle(chi)[0])]
dd=primitive(reduce(lambda a,b:a.gcd(b),zp))
assert dd.total_degree()==0
print("The actual chi=D=0 case is impossible by its unit primitive gcd.")

spdata=json.loads((here/'support.json').read_text())
def rows(f):
    out=[fmpz_poly() for _ in range(f.degrees()[1]+1)]
    for (i,j,k),a in f.to_dict().items():
        assert not i
        out[j]+=fmpz_poly([0]*k+[int(a)])
    return out
def padded(P,Q):
    rr=wu(P.resultant(Q,1))
    if direct:
        p,q=rows(P),rows(Q);m,n=len(p)-1,len(q)-1
        cap=m*Q.degrees()[2]+n*P.degrees()[2]
        assert rr.degree()<=cap
        i=0;t=200
        while i<=cap:
            a,b=fmpz_poly([x(t) for x in p]),fmpz_poly([x(t) for x in q])
            if a.degree()==m and b.degree()==n:
                assert a.resultant(b)==rr(t)
                i+=1
            t+=1
    return rr
def wn(a,p):
    rr=padded(a,p)
    # To strip safely, compute the exact polynomial norm first; the old
    # parameter guards contain w as well, so only common x-only factors go.
    h=C.from_dict({(0,0,i):int(c) for i,c in enumerate(rr.coeffs())})
    return wu(primitive(sat(h,g)))
def onKlin(p):return primitive(sat(raw_at(p,ks[0],ks[1]),g*ks[1]))

Omega,Zeta,XX=fmpq_poly([1]),fmpq_poly(),fmpq_poly([0,1])
def tr(v):
    while v and not v[-1]:v.pop()
    return v
class Quot:
    def __init__(self,coeff):
        self.f=fmpq_poly(list(coeff))
        self.p=[Omega]
    def inv(self,a):
        h,s,_=a.xgcd(self.f)
        assert h==Omega
        return s%self.f
    def rem(self,a,b):
        a=a[:]
        bi=self.inv(b[-1])
        for j in range(len(a)-len(b),-1,-1):
            c=(a[j+len(b)-1]*bi)%self.f
            if c:
                for i,u in enumerate(b):a[i+j]=(a[i+j]-c*u)%self.f
            assert not a[j+len(b)-1]
        return tr(a)
    def gcd(self,a,b):
        a,b=tr(a[:]),tr(b[:])
        while b:a,b=b,self.rem(a,b)
        if not a:return a
        return [s*self.inv(a[-1])%self.f for s in a]
    def div(self,a,b):
        c=[Zeta]*(len(a)-len(b)+1)
        a=a[:];bi=self.inv(b[-1])
        for j in range(len(c)-1,-1,-1):
            c[j]=(a[j+len(b)-1]*bi)%self.f
            for i,r in enumerate(b):a[i+j]=(a[i+j]-c[j]*r)%self.f
        assert not any(a)
        return tr(c)
    def trimby(self,a,b):
        assert b
        while len(a)>1:
            c=self.gcd(a,b)
            if len(c)<=1:break
            a=self.div(a,c)
        return a
    def spec(self,f,w0=None):
        ixs=f.to_dict()
        for _ in range(len(self.p),1+max((k for i,j,k in ixs),default=0)):
            self.p.append(self.p[-1]*XX%self.f)
        if w0 is None:
            assert f.degrees()[0]<=0
            vv=[Zeta]*max(1,f.degrees()[1]+1)
            for (_,j,k),c in ixs.items():vv[j]+=int(c)*self.p[k]
        else:
            ws=[Omega]
            for i in range(f.degrees()[1]):ws.append(ws[-1]*w0%self.f)
            vv=[Zeta]*max(1,f.degrees()[0]+1)
            for (i,j,k),c in ixs.items():vv[i]+=int(c)*self.p[k]*ws[j]%self.f
        return tr([v%self.f for v in vv])
    def value(self,q,w0):
        a,b=self.spec(mp(q.a),w0),self.spec(mp(q.b),w0)
        assert len(b)==1
        return (a[0]*self.inv(b[0])%self.f) if a else Zeta
    def grid(self,p,w0):
        f=[Omega]
        for t in p:
            h=[Zeta]*(len(f)+1)
            for j,c in enumerate(f):
                h[j]=(h[j]-t*c)%self.f
                h[j+1]=(h[j+1]+c)%self.f
            f=h
        return f

seen=set()
tests=(
 ('Knonzero',ks[:2],ks[:2],ks[2],14),
 ('Klinear',[ks[2],onKlin(m),onKlin(q)],[ks[2],onKlin(m),onKlin(q)],J,58),
 ('dropslopes',[r0,r1,s0,s1],[r0,r1,s0,s1],J,88))
for label,pr,pp,Jp,deg in tests:
    ps=[wn(Jp,h) for h in pr]
    support=spdata[label]
    Gx=prod((fmpz_poly(a)**e for a,e in support),start=fmpz_poly([1]))
    Gcd=reduce(lambda a,b:a.gcd(b),ps)
    fac,rem=divmod(Gcd,Gx)
    assert fac.degree()==0 and not rem and Gx.degree()==deg
    print(f"{label}: full projected gcd degree {deg}.")
    for coeff,e in support:
        if coeff==[1,-1,1]:continue
        F=Quot(coeff)
        guard=F.spec(g)
        assert guard
        cond=ks if label=='Knonzero' else [J]+pp
        hh=reduce(F.gcd,[F.spec(p) for p in cond])
        d1=len(hh)-1
        ff=F.trimby(hh,guard)
        d2=len(ff)-1
        tag=(label,coeff[-1])
        expected={('Knonzero',1):(0,0),('Klinear',8):(1,1),('Klinear',1):(0,0),
           ('dropslopes',7):(1,0),('dropslopes',8):(1,0),('dropslopes',16):(1,1),('dropslopes',1):(0,0)}
        assert (d1,d2)==expected[tag]
        seen.add(tag)
        if d2==0:
            print(f"  x field degree {len(coeff)-1}: omega {d1} -> 0.")
            continue
        assert d2==1
        w0=-ff[0]
        vv=reduce(F.gcd,[F.spec(p,w0) for p in (K,m,q)])
        count=1 if label=='Klinear' else 2
        assert len(vv)-1==count
        xs=[Zeta,Omega,XX%F.f,F.value(y,w0),F.value(u,w0)]
        hh=F.trimby(vv,F.grid(xs,w0))
        assert len(hh)-1==count
        chi0=F.spec(cle(chi)[0],w0)
        assert chi0 and len(F.trimby(hh,chi0))-1==count
        assert not F.rem(F.spec(ev,w0),hh)
        print(f"  x field degree {len(coeff)-1}: one omega; E vanishes on the entire degree-{count} actual fifth gcd.")
assert len(seen)==7
print("The actual fifth diagonal is zero whenever these proper fourth and fifth rows are consecutive; no other placement is claimed.")
