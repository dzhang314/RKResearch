"""Raw15 necessarily has an interposed pure or unit raw14."""
from pathlib import Path
from hashlib import sha256
from functools import reduce
from itertools import combinations
from math import prod
import os,sys
from flint import fmpz_poly,fmpq_poly
here=Path(__file__).resolve().parent
roots=[Path(r) for r in os.environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(os.pathsep)]
name,digest=next(r for r in (here/"PINNED.tsv").read_text().splitlines()
                 if "-consecutive-zero-fifth-diagonal-exclusion\t" in r).split("\t")
src=next(r/name for r in roots if (r/name/"SHA256SUMS").is_file() and
         sha256((r/name/"SHA256SUMS").read_bytes()).hexdigest()==digest)
sys.path.insert(0,str(src))
from scalar import (x,w,y,u,a0,k,q2,slope,Q,E,I,mul,sn,hull,ip,sc,su,add,
                    cle,sat,mp,C,A,W,Z,direct,main_identities,wu)
from algebra import primitive
p3,p4,L,D,GG,WW=main_identities()
d=w*(u-y)/(1+w)
N=w*E(p4,u)-E(L,u)
g=A*(A-1)*(A+1)*(A-2)*(2*A-1)*W*(W+1)
for a in (q2,N,u,u-1,u-x,u-y,slope):g*=mp(a.a)*mp(a.b)
X=hull((0,))
alpha=[a0,k]
c=sc(mul(sn(1),sn(x)),d*d*u*(u-y)/N)
s0=(Q(1),x,u);B0=(-E(L,1),-E(L,x),N)
# Pure row: no division by the weighted carrier's actual H/beta.
r=E(alpha,y)
Jy=y-u-d-E(D,y)
AC=r*Jy+E(c,y)
AL=-E(L,y)*r*Jy
if direct:
    f=ip((Q(0),)+s0,[Q(0)]+list(B0))
else:
    f=su(mul([w*(u-y)-u/4,Q(1)/4],p3),L)
assert len(f)==4 and not E(f,0)
assert all(not (E(f,a)-b) for a,b in zip(s0,B0))
Jg=I(mul(sn(y),f))
fit=ip(s0,[E(Jg,a)/b for a,b in zip(s0,B0)])
TC,TL=E(fit,y),E(Jg,y)
pp=AC*TL-AL*TC
G0=g
for a in (r,Jy):G0*=mp(a.a)*mp(a.b)
assert not primitive(sat(mp(pp.a),G0)).total_degree()
qp=mp((u-y).a)**3*mp(r.a)**2*A*A*(A+1)*(A-1)**2
fac,rest=divmod(mp(pp.a),qp)
assert rest.is_zero() and fac and fac.total_degree()==0
print("Delayed pure raw13: the two affine equations have determinant supported wholly on actual nonzero guards, with no B_y division.")

# Literal unit raw13. The Xp4 interpolation uses only the true 0,1,x samples.
IpX=I(mul(X,p4))
psi=ip((Q(0),Q(1),x),[u*a0,E(IpX,1)/E(L,1),E(IpX,x)/E(L,x)])
e5=E(IpX,u)+N*E(psi,u)-u*E(p4,u)*d
pb=su(mul([u*(w-Q(1)/4),Q(1)/4],p4),mul(X,L))
assert len(pb)==5 and not E(pb,0)
assert not (E(pb,u)-u*N)
IB=I(pb)
eH=(x-1)*E(IB,u)+u*(u-1)*N*E(IB,x)/(x*E(L,x))-u*(u-x)*N*E(IB,1)/E(L,1)
eC=(u+d+E(D,0))*a0-E(c,0)
eqs=(e5,eH,eC)
g0=g*mp(a0.a)*mp(a0.b)
for z in eqs:g0*=mp(z.b)
G=[primitive(sat(mp(e.a),g0)) for e in eqs]
assert [p.degrees() for p in G]==[(0,5,10),(0,5,10),(0,6,12)]
def rows(f):
    out=[fmpz_poly() for _ in range(f.degrees()[1]+1)]
    for (i,j,k),a in f.to_dict().items():
        assert not i
        out[j]+=fmpz_poly([0]*k+[int(a)])
    return out
def padded(P,Q):
    R=P.resultant(Q,1)
    if direct:
        p,q=rows(P),rows(Q);m,n=len(p)-1,len(q)-1
        cap=m*Q.degrees()[2]+n*P.degrees()[2]
        rr=wu(R)
        assert rr.degree()<=cap
        i,t=0,100
        while i<=cap:
            a,b=fmpz_poly([r(t) for r in p]),fmpz_poly([r(t) for r in q])
            if a.degree()==m and b.degree()==n:
                assert a.resultant(b)==rr(t)
                i+=1
            t+=1
    return R
P=primitive(sat(reduce(lambda a,b:a.gcd(b),[padded(a,b) for a,b in combinations(G,2)]),g0))
assert P==(A*A-3*A+1)**3*(A*A-A+1)**6
print("Delayed unit raw13: the three padded projections have joint support (x^2-3*x+1)^3*(x^2-x+1)^6.")
Z0,Z1,XX=fmpq_poly(),fmpq_poly([1]),fmpq_poly([0,1])
F=fmpq_poly([1,-3,1])
def trim(l):
    while l and not l[-1]:l.pop()
    return l
def cv(f):
    arr=[Z0]*(f.degrees()[1]+1)
    for (i,j,k),c in f.to_dict().items():arr[j]=(arr[j]+int(c)*(XX**k %F))%F
    return trim(arr)
def inv(v):
    g,a,_=v.xgcd(F);assert g==Z1;return a%F
def rem(f,b):
    w=f[:];c=inv(b[-1])
    for k in range(len(w)-len(b),-1,-1):
        a=(w[k+len(b)-1]*c)%F
        for j,r in enumerate(b):w[j+k]=(w[j+k]-a*r)%F
    return trim(w)
def gcd(f,b):
    while b:f,b=b,rem(f,b)
    return [(x*inv(f[-1]))%F for x in f] if f else f
assert reduce(gcd,map(cv,G))==[Z1]
assert 1-4<0
print("The original golden field has constant omega gcd, and the other quadratic has no real root.")

# Formal sign identity control: the same signed integral is exercised
# with either orientation and with zero, one, or two squared prior labels.
from fractions import Fraction
from itertools import combinations as subsets
from sympy import Symbol,integrate
T=Symbol('T')
for a in (Fraction(-4,3),Fraction(7,5)):
    for k0 in range(3):
        for others in subsets((Fraction(1,2),Fraction(-2,3),Fraction(3,2)),k0):
            f=T*(T-a)*prod((T-t)**2 for t in others)
            assert (integrate(f,(T,0,a))*a)<0
print("Formal early repeats are excluded by the strict-sign degree-at-most-six primitive; only pure or literal unit can interpose at raw14.")
