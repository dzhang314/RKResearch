"""Exact bivariate entrance resultant and fixed-fibre nonidentity for the movable horizon."""
import runpy
import sys
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from flint import fmpz_mpoly_ctx
import sympy as S
from fractions import Fraction

l,r,t,Y=S.symbols("l r t Y")
Q=S.Rational
G=lambda x:x**5-5*x**4/2+Q(25,11)*x**3-Q(10,11)*x*x+5*x/33-Q(1,132)
G4=lambda x:x**4-2*x**3+Q(4,3)*x*x-x/3+Q(1,42)
D=S.cancel((G4(l)*G(r)-G4(r)*G(l))/(r-l))
Num=D*(Y-l)*G(Y)+G(r)*(G(l)*G4(Y)-G4(l)*G(Y))
m0=S.cancel(Num.subs(Y,t)/((t-l)*(t-r)))
Sv=lambda x:x*x*(x-r)**2
Is=lambda x:x**5/5-r*x**4/2+r*r*x**3/3
f0=S.cancel((G(l)*(Is(t)-Sv(t)*(t-l))-G(t)*Is(l))/(t-l))
ctx=fmpz_mpoly_ctx.get(("t","l","r"))
def prim(f):return S.Poly(f,t,l,r,domain=S.QQ).clear_denoms()[1].primitive()[1].as_expr()
def ff(fr):return ctx.from_dict({k:int(v)for k,v in S.Poly(fr,t,l,r,domain=S.ZZ).terms()})
def rr(f):return sum(int(k)*l**i*r**j for (a,i,j),k in f.to_dict().items())
M,F=prim(m0),prim(f0)
m,f=ff(M),ff(F)
assert m.degrees()==(4,4,4) and f.degrees()==(4,5,2)
res=m.resultant(f,"t")
a,fac=res.factor()
assert res==a*(fac[0][0]**fac[0][1])*(fac[1][0]**fac[1][1])*(fac[2][0]**fac[2][1])
assert sorted((p.degrees(),n)for p,n in fac)==[((0,1,0),4),((0,4,0),4),((0,16,24),1)]
small=[rr(p)for p,n in fac if n==4]
assert S.cancel(small[0]*small[1]/G(l)).is_constant()
older=next(p for p,n in fac if n==1)
R=S.Poly(rr(older),l,r,domain=S.ZZ)
rh=sha256(("\n".join(f"{i},{j}:{v}"for ((i,j),v) in R.terms())+"\n").encode()).hexdigest()
assert len(R.terms())==425 and rh=="062f469fe848d75b1ce31b41fd429513e871786823e5ff4f0e6eb6103ceb850d"
L=Q(3,5)
P=S.Poly(R.as_expr().subs(l,L),r,domain=S.QQ).monic()
assert P.degree()==24 and P.is_irreducible
assert sha256((",".join(map(str,P.all_coeffs()))+"\n").encode()).hexdigest()=="2d0bffbc147be0524f345b94cb00803e9a8f06763865704cbde9c3edbc432a91"
# Degree retention in r under l=3/5 plus primitivity is itself a
# characteristic-zero irreducibility proof over Q(l).
assert S.Poly(S.Poly(R.as_expr(),r,domain=S.QQ[l]).primitive()[0],l).degree()==0
print("Exact varied entrance: bidegree (16,24), irreducible P24 specialization, R hash",rh,flush=True)

m,f=(S.Poly(a,t,domain=S.ZZ[l,r])for a in (M,F))
ss=m.subresultants(f)
assert [u.degree()for u in ss]==[4,4,3,2,1,0]
AA,BB=ss[-2].all_coeffs()
assert S.Poly(AA.subs(l,L),r,domain=S.QQ).gcd(P).degree()==0
for T in (m,f):
    assert S.Poly(T.LC().subs(l,L),r,domain=S.QQ).gcd(P).degree()==0
    a,b=ff(AA),ff(-BB)
    z=ff(S.Integer(0))
    for i in range(5):
        z+=ff(T.nth(i))*a**(4-i)*b**i
    assert z%older==0
print("Actual second t is rational over the regular entrance; leading guards present in exact real fibre",flush=True)

def row(t):
    t=Fraction(t)
    a=(12*t*t-45*t+40)/(15*(t-2)**2)
    b=2/t; v=t*a
    w=v**3*(3*v*v-15*v+20)/16
    return [a*(a-1)*a**j-w*b*(b-1)*b**j for j in range(4)]
assert S.Matrix([row(t) for t in (Fraction(1,2),3,4,5)]).det()==Q(44884160323782064431049904,508947195424394805908203125)
print("Actual two-atom contact family spans the whole dual of B5",flush=True)

p=ArgumentParser()
paths=Path(__file__).resolve().parents[1]
p.add_argument("--positions",type=Path,default=paths/"erk12-twenty-f8-movable-old-all-positions/verify.py")
p.add_argument("--ingress",type=Path,default=paths/"erk12-twenty-f8-movable-old-ingress/verify.py")
p.add_argument("--old",type=Path,default=paths/"erk12-twenty-one-real/build21.py")
arg=p.parse_args()
assert sha256(arg.positions.read_bytes()).hexdigest()=="87d209d2095cf45ec5d8d37ec2c0b2fd27c6e4e410477433fa957823587b04e8"
save=sys.argv[:]
sys.argv=[str(arg.positions),"--ingress",str(arg.ingress),"--old",str(arg.old)]
try:
    result=runpy.run_path(str(arg.positions))
finally:
    sys.argv=save
assert len(result["tests"])==4 and all(len(x)==6 for x in result["tests"])
print("Same actual algebraic fibre gives nonzero late norm in every physical r slot; finite reduction, not a census")
