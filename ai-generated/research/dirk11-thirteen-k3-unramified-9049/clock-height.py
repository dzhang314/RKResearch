"""Recompute exact coefficient and root bounds used in height-replay.mjs."""
import json
from fractions import Fraction as Q
from pathlib import Path

from flint import fmpz_poly, fmpz_mpoly_ctx

here=Path(__file__).resolve().parent
co=list(map(int,json.loads((here/"d360.json").read_text())))
assert len(co)==361 and co[-1].bit_length()==686
g=fmpz_poly(co)
for _ in range(4):
    v=g.coeffs()
    g=fmpz_poly(v[::2])**2-fmpz_poly([0,1])*fmpz_poly(v[1::2])**2
u=list(map(int,g.coeffs()))
bits=sum(k*k for k in u).bit_length()
assert bits==22161 and Q(bits,32*360)<Q(481,250)
def dominates(co,r):
    return abs(co[-1])*r**(len(co)-1)>sum(abs(v)*r**j for j,v in enumerate(co[:-1]))
assert dominates(u,Q(9,5)**16) and dominates(u[::-1],Q(59,5)**16)
t=49898940326153745887083539334598098849623833636168814344480370
lead=co[-1]
assert t.bit_length()==205 and all(a*pow(t,360-i,lead)%lead==0 for i,a in enumerate(co))

ctx=fmpz_mpoly_ctx.get(("z","a","p","r","x"))
z,a,p,r,x=ctx.gens()
def ev(P,t):
    o=ctx.constant(0)
    for v in reversed(P):o=o*t+v
    return o
j4=[1,-14,56,-84,42]
j5=[-1,20,-120,300,-330,132]
H=[z**i*(j5[i]*ev(j4,z)-(j4[i] if i<5 else 0)*ev(j5,z)) for i in range(6)]
def quotient(P,a):
    u=P[:]
    for i in range(len(u)-1,0,-1):u[i-1]+=u[i]*a
    return u[1:],u[0]
R,rem=quotient(H,1)
assert not rem
S,_=quotient(R,a)
s0,s1,s2,leader=S
pc=[-18*s0,6*s1-9*s0,s1-3*s2-s0,2*leader]
L=p*p*(s2-leader*p)-(p+6)*s0
H0=12*L
ell=3*L-leader*p**3
mu=p*(p+6)*s0
D=10*(2*p+3)
B=lambda x:ell*x-mu
C=lambda x:((8*p+6)*x-2*p)*B(x)-p*x*(x-1)*H0
F=C(x)*(B(x)+H0*(x-1))-D*(x-1)*B(x)**2
G=D*B(r)*(x-1)*B(x)-(B(r)+H0*(r-1))*C(x)
def stats(polys, vars, xidx=4):
    raw={}
    for poly in polys:
        for ex,v in poly.terms():
            key=(id(poly),ex[xidx]) if len(polys)>1 else ex[xidx]
            if key not in raw:raw[key]=[0,[0]*vars]
            raw[key][0]+=abs(int(v))
            for i in range(vars):
                raw[key][1][i]=max(raw[key][1][i],int(ex[i]))
    return max(v[0] for v in raw.values()),tuple(max(v[1][i] for v in raw.values()) for i in range(vars))
expected=[(53088,(9,)),(2247048,(9,3)),(100834120317888,(18,6,7)),(581451890152320,(18,6,7,1))]
data=[stats(R,1),stats(pc,2),stats([F],3),stats([G],4)]
assert data==expected,data
assert 9*Q(481,250)+(53088-1).bit_length()+2 < 36
assert 9*Q(481,250)+(53088-1).bit_length()+1 < 35
for (s,deg),lim in zip(data[1:],[146,1315,2633],strict=True):
    hb=[Q(481,250),35,146,1315]
    assert sum(x*y for x,y in zip(deg,hb))+((s-1).bit_length()+1)<lim
assert 253<2**8
print("D360: h(z) < 481/250 bits; 5/59 < |z| < 9/5; integral scale 205 bits.")
print("Clock coefficient norm/multidegree bounds:",data)
print("Input heights in bits: 1.924, 35, 12, 12, 12, 146, 1315, 2633, 2, 2.")

uz=Q(9,5)
C=360*sum(map(abs,co))*uz**359
ua=2*t**9*53088*uz**9
up=2*t**9*2247048*uz**9*ua**3
ur=2*t**18*100834120317888*uz**18*ua**6*up**7
us=2*t**18*581451890152320*uz**18*ua**6*up**7*ur
thresholds=[235,662,5215,10339]
for k,u in zip(thresholds,[ua,up,ur,us],strict=True):
    assert 9049**(k-1)<=2*C*u<9049**k
print("Sufficient integral-trace reconstruction thresholds (a, p0, r, s):",thresholds)
