"""Exact original old half-horizon alignment, with one checked residue place."""
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
from os import environ
import sys
import sympy as S
from flint import fmpz_poly

here=Path(__file__).resolve().parent
sources={}
for line in (here/"prior.sha256").read_text().splitlines():
    h,n=line.split()
    p=here.parent/n
    if not p.exists():p=Path(environ["RK_RESEARCH_DIR"])/n
    m=(p/"MANIFEST.sha256").read_bytes()
    assert sha256(m).hexdigest()==h
    for r in m.decode().splitlines():
        sd,f=r.split()
        assert sha256((p/f).read_bytes()).hexdigest()==sd
    sources[n]=p
sys.path.insert(0,str(sources["erk12-f11-real-dense-six-three-contacts"]))
import model as md
F,R,X=md.F,md.R,md.X
sig=md.sigma
TH=md.T
Xsym=S.Symbol("X")
J5=S.Poly(S.jacobi(5,1,1,2*Xsym-1),Xsym).monic().as_expr()
U0=S.Poly(S.cancel(J5/(Xsym-S.Rational(1,2))),Xsym)
uL=list(reversed(U0.all_coeffs()))
ef=lambda p,t:F(p.evaluate(X,t))
def VH(p):
    return R.from_dict({j:v/(j[0]+1)for j,v in p.items()})
H=[VH(p)for p in (md.HA,md.HB)]
rho=F(1)/2
U=sum(F(c)*rho**i*X**i for i,c in enumerate(uL))
as1,ass=ef(U,F.one),ef(U,sig)
P=[]
for V in H:
    a,b=ef(V,F.one),ef(V,sig)
    top=(sig-1)*V*as1*ass-U*((sig-X)*a*ass+(X-1)*b*as1)
    r=top.exquo((X-1)*(X-sig))
    assert r.degree()==3
    P.append(r)
res=F(P[0].resultant(P[1]))
poly=S.Poly(res.numer.as_expr(),TH)
assert poly.degree()==222 and res.denom.degree()==222
def fl(v):
    z=v.clear_denoms(convert=True)[1].primitive()[1]
    if z.LC()<0:z=-z
    return fmpz_poly(list(map(int,reversed(z.all_coeffs()))))
num=fl(poly)
scale,factors=num.factor()
assert scale==1 and sorted((f.degree(),e)for f,e in factors)==[(2,6),(4,3),(28,3),(114,1)]
from math import prod
assert prod((f**e for f,e in factors),start=fmpz_poly([1]))==num
g={f.degree():S.Poly(sum(int(c)*TH**i for i,c in enumerate(f.coeffs())),TH)
   for f,e in factors}
# factor_list over QQ checks the same primitive irreducible partition separately.
qf=S.factor_list(poly)[1]
assert sorted((f.degree(),e)for f,e in qf)==[(2,6),(4,3),(28,3),(114,1)]
assert all(fl(f)==fl(g[f.degree()])for f,e in qf)
assert all(S.Poly((sig-1).numer.as_expr(),TH).rem(g[k]).is_zero for k in (2,4))
assert S.Poly(ass.numer.as_expr(),TH).rem(g[28]).is_zero
print("characteristic-zero irreducible numerator factors 2^6,4^3,28^3,114; first three violate sigma!=1 or U_z(rho*sigma)!=0")
big=g[114]
print("degree114 primitive coefficient sha256",sha256(("\n".join(map(str,big.all_coeffs()))+"\n").encode()).hexdigest())

# Exact Euclidean relations over QQ(theta), and all denominators at one
# explicitly specified residue place of the irreducible degree114 field.
Q2,R2=P[0].div(P[1]); Q1,R1=P[1].div(R2)
assert P[0]==Q2*P[1]+R2 and P[1]==Q1*R2+R1
assert (R2.degree(),R1.degree())==(2,1)
p,t=101,33
def rm(a):
    a=Fraction(str(a))
    assert a.denominator%p
    return a.numerator*pow(a.denominator,-1,p)%p
def hom(q):
    return sum(rm(v)*pow(t,d[0],p)for d,v in q.items())%p
def E(f):
    if not f:return 0
    n,d=hom(f.numer),hom(f.denom)
    assert d!=0
    return n*pow(d,-1,p)%p
def PE(f,x):
    return sum(E(v)*pow(x,j[0],p)for j,v in f.items())%p
assert int(big.LC())%p and int(big.eval(t))%p==0
for H0 in P+[Q2,R2,Q1,R1,U,md.HA,md.HB]:
    for c in H0.values():E(c)
assert E(P[1].LC) and E(R2.LC) and E(R1.LC)
x=-E(R1.get((0,),F.zero))*pow(E(R1.LC),-1,p)%p
s=E(sig)
assert x==37 and s not in (0,1,x) and PE(U,x)
assert all(PE(a,x)==0 for a in P)
rr=E(rho)
z=rr
v0,v1=rr*s%p,rr*x%p
ww=rm("64/525")
A=(rm("1/4")-rm("1/3")*(v0+v1)+rm("1/2")*v0*v1-ww*(z-v0)*(z-v1))%p
B=(rm("1/5")-rm("1/4")*(v0+v1)+rm("1/3")*v0*v1-ww*z*(z-v0)*(z-v1))%p
assert A==22
y=B*pow(rr*A%p,-1,p)%p
assert y==97 and y not in (0,1,s,x) and PE(U,y)
xa,xb=PE(md.HA,x),PE(md.HB,x)
assert xa or xb
cut=(xb*PE(P[0],y)-xa*PE(P[1],y))%p
assert cut==10
print("F101 at theta=33: original and both Euclidean quotient coefficients integral, leading pivots live")
print("forced x=37, true Radau linear coefficient 22, forced y=97, actual two-mode y cut 10")
