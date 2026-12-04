"""Exact raw13 pure and literal-unit equations after actual retained raw14."""
from pathlib import Path
from hashlib import sha256
from flint import fmpq_poly
import os,sys
here=Path(__file__).resolve().parent
roots=[Path(r) for r in os.environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(os.pathsep)]
name,digest=next(r for r in (here/"PINNED.tsv").read_text().splitlines()
                 if "-consecutive-zero-fifth-diagonal-exclusion\t" in r).split("\t")
src=next(r/name for r in roots if (r/name/"SHA256SUMS").is_file() and
         sha256((r/name/"SHA256SUMS").read_bytes()).hexdigest()==digest)
sys.path.insert(0,str(src))
from scalar import (x,w,y,u,q2,d0,slope,mu,k,a0,Q,E,I,mul,sn,hull,ip,sc,su,
                    cle,sat,mp,C,A,W,direct,main_identities)
from algebra import primitive,res2
p3,p4,L,D,G,WR=main_identities()
delta=w*(u-y)/(1+w)
g=A*(A-1)*(A+1)*(A-2)*(2*A-1)*W*(W+1)
for a in (q2,d0,u,u-1,u-x,u-y,slope):g*=mp(a.a)*mp(a.b)
ns=(Q(1),x,y);bs=(-E(L,1),-E(L,x),-E(L,y))
p5=mul(p4,sn(u));J5=I(p5);N=w*E(p4,u)-E(L,u)
if direct:
    IpX=I(mul(hull((0,)),p4))
    psi=ip(ns,[-E(IpX,s)/b for s,b in zip(ns,bs)])
    chi=su(psi,sc([a0,k],u))
else:
    chi=ip(ns,[-E(J5,s)/b for s,b in zip(ns,bs)])
alpha=[a0,k]
assert not (E(D,u)-(1+w)*mu*u/w)
# Pure raw13: the actual fourth commutator row and paid scalar error
# give two affine rows in the actual ratio r=G/F (the actual N may be zero).
r0=(delta+E(D,u))*E(alpha,u)
r1=r0*N-delta*delta*E(p4,u)
s0=E(chi,u);s1=-E(J5,u)
T=r0*s1-r1*s0
f=mp((u-1).a)*mp((u-x).a)*mp(u.a)**3*mp((u-y).a)**3*(A-1)**2
assert primitive(mp(T.a))==primitive(f)
print("Pure raw13: exact determinant is a nonzero constant times the original fourth-clock guard product after clearing denominators.")

# Unit raw13: no unearned guard alpha(0) != 0.
h=su(mul([u*(w-Q(1)/4),Q(1)/4],p4),mul(hull((0,)),L))
assert len(h)==5 and not E(h,0) and not (E(h,u)-u*N)
Ih=I(h)
qh=ip(ns,[E(Ih,s)/b for s,b in zip(ns,bs)])
Eq=(E(chi,0),E(qh,0))
GU=g
for f in Eq:GU*=mp(f.b)
U=[primitive(sat(mp(f.a),GU)) for f in Eq]
assert [p.degrees() for p in U]==[(0,2,6),(0,2,6)]
R=primitive(sat(res2(*U,1),GU))
assert R==(3*A*A-7*A+3)*(A*A-A+1)**2
F=fmpq_poly([3,-7,3]);O,Z,XX=fmpq_poly([1]),fmpq_poly(),fmpq_poly([0,1])
def tr(f):
    while f and not f[-1]:f.pop()
    return f
def transform(q):
    cs=[Z]*(q.degrees()[1]+1)
    for (i,j,k),v in q.to_dict().items():
        assert i==0
        cs[j]=(cs[j]+int(v)*(XX**k % F))%F
    return tr(cs)
def inv(p):
    g,u,_=p.xgcd(F);assert g==O;return u%F
def rem(a,b):
    s=a[:];bi=inv(b[-1])
    for i in range(len(s)-len(b),-1,-1):
        t=s[i+len(b)-1]*bi%F
        for j,c in enumerate(b):s[i+j]=(s[i+j]-t*c)%F
    return tr(s)
def gcd(a,b):
    while b:a,b=b,rem(a,b)
    return [u*inv(a[-1])%F for u in a] if a else a
W0=-fmpq_poly([5])/3
assert gcd(*map(transform,U))==[-W0,O]
def ev(f,a):
    p=Z
    for c in reversed(f):p=(p*a+c)%F
    return p
assert not ev(transform(mp(slope.a)),W0)
assert ev(transform(mp(slope.b)),W0)
print("Literal unit raw13: exact x support is (3x^2-7x+3)(x^2-x+1)^2; the sole original real field forces omega=-5/3 and zero fourth slope.")
