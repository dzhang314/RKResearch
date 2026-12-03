"""Actual Hermite ranks and the complete 60-place F10 Lobatto source veto."""
from hashlib import sha256
from itertools import permutations
from math import prod
from pathlib import Path
import os
import sympy as S
from flint import fmpz_mod_poly_ctx

here=Path(__file__).resolve().parent
repo=Path(os.environ.get("RK_RESEARCH_DIR",str(here.parent)))
deps=[
    ("erk12-f10-six-and-five-label-closures","497a377d1ff8ce10f9900f65bdfa32d36eef3e2827120e29683a57d453964cd2"),
    ("erk12-f10-four-label-clock-staircase-veto","63697e0b901a2d6a12d5461b58c5550e265bcf0d9e24c5e9f66ae2332cdeee49"),
]
for n,h in deps:
    p=repo/n
    if not p.exists():p=here.parent/n
    assert sha256((p/"MANIFEST.sha256").read_bytes()).hexdigest()==h
    for row in (p/"MANIFEST.sha256").read_text().splitlines():
        g,b=row.split()
        assert sha256((p/b).read_bytes()).hexdigest()==g

u,v,w,x,theta=S.symbols("u v w x theta")
def ri(t,j):return S.Matrix([t**(k+1)/(k+1)for k in j])
def re(t,j):return S.Matrix([t**k for k in j])
def mat(j):
    return [ri(u,j),ri(v,j),re(u,j),re(v,j)]
j=range(1,5)
A=S.Matrix.hstack(*mat(j))
assert S.factor(A.det(method="domain-ge"))==-u**4*v**4*(u-v)**4/120
j=range(5)
A=S.Matrix.hstack(*mat(j),ri(w,j))
assert S.factor(A.det(method="domain-ge"))==-u**2*v**2*w*(u-v)**4*(u-w)**2*(v-w)**2/120
print("Pinned lower count flags and exact original all-clock Hermite determinants")

Gc=[-1,20,-120,300,-330,132]
Vs=[40,-45,12]
Nu=[1000,-1840,1215,-345,36]
De=[16200,-47000,55415,-34020,11475,-2016,144]
poly=lambda c,z:sum(k*z**j for j,k in enumerate(c))
G=poly(Gc,x)/132
assert S.Poly(G,x).LC()==1
for j in range(5):
    assert S.integrate(x**(j+1)*(1-x)*G,(x,0,1))==0
aa=poly(Vs,theta)/(15*(theta-2)**2)
bb=2/theta
v0=aa*theta
w0=v0**3*(3*v0**2-15*v0+20)/16
la=lambda f:S.cancel(f.subs(x,aa)-w0*f.subs(x,bb))
P=x*x*(x-1)**2
sigma=S.cancel(la(S.diff(x*P,x))/la(S.diff(P,x)))
assert S.cancel(sigma-poly(Vs,theta)*poly(Nu,theta)/(theta*poly(De,theta)))==0
print("Exact degree-five Lobatto orthogonality and original guarded degree-seven old ratio")

p=653
fp=fmpz_mod_poly_ctx(p)
X=fp([0,1]); one=fp([1])
roots=fp(Gc).roots()
nodes=sorted(int(u)for u,k in roots)
assert nodes==[66,178,327,476,588] and all(k==1 for _,k in roots)
assert all(x not in [0,1]for x in nodes)
mesh=prod((X-u for u in nodes),start=one)
assert mesh==fp(Gc)*pow(132,-1,p)
F=X*mesh
assert F.degree()==6 and F[6]==1
sn=fp(Vs)*fp(Nu);sd=X*fp(De)
cnt=0
for c1,c2,c3 in permutations(nodes,3):
    mod=c1*sn-c2*sd
    assert mod.degree()==7 and mod[7]
    mod=mod*pow(int(mod[7]),-1,p)
    i0=X.inverse_mod(mod); i2=(X-2).inverse_mod(mod)
    assert (X*i0)%mod==((X-2)*i2)%mod==one
    aa=(fp(Vs)*i2*i2*pow(15,-1,p))%mod
    bb=(2*i0)%mod
    vv=(X*aa)%mod
    ww=(vv**3*(3*vv**2-15*vv+20)*pow(16,-1,p))%mod
    ap=c1*aa%mod; bp=c1*bb%mod
    K3=X*(X-c1)*(X-c2)
    Z=(K3**2*(X-c3)).derivative()
    assert Z.degree()==6 and Z[6]==7
    old=F-pow(7,-1,p)*Z
    assert old.degree()<=5 and not (old % K3)
    def ev(y):
        v=fp([0])
        for i in reversed(range(old.degree()+1)):
            v=(v*y+old[i])%mod
        return v
    gate=ev(ap)-ww*ev(bp)
    assert gate.gcd(mod)==one, (c1,c2,c3)
    assert (gate*gate.inverse_mod(mod))%mod==one
    cnt+=1
assert cnt==60
print("Split prime 653: 60 full degree-seven monic fibres, old denominators and all true source gates units")
