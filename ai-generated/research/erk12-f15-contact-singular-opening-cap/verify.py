"""Singular parameters of the original physical F8 opening, not a fitted chart."""
from hashlib import sha256
import json
from os import environ
from pathlib import Path
from sympy import Poly,QQ,Rational as Q, symbols, factor

R=Path(environ.get("RK_RESEARCH_DIR",Path(__file__).resolve().parent.parent))
raw=(R/"erk11-fourteen-joint-positive-shifts"/"opening.json").read_bytes()
assert sha256(raw).hexdigest()=="cecfcb9f06d3b9d59cee5b6a57a41e3116fdf649b01489feb5ffd148a3b533f8"
record=json.loads(raw)
t=symbols("t")
P=Poly(12*t*t-45*t+40,t,domain=QQ)
assert P.is_irreducible
def p(v):return Poly.from_list(list(map(Q,v[::-1])),t,domain=QQ)
def v(v0):
    u=p(v0)
    if u.is_zero:return 100
    i=0
    while u.rem(P).is_zero:
        i+=1
        u=u.exquo(P)
    return i
def residue(entry,r):
    n,d=map(p,entry)
    assert not d.rem(P).is_zero
    assert (n-r*d).rem(P).is_zero
poleA=[(i,j,v(p),v(q))for i,l in enumerate(record["A"],1)for j,(p,q)in enumerate(l,1)if v(p)<v(q)]
assert poleA==[(8,1,0,1),(8,6,0,1),(8,7,0,1)]
polePi=[(i,j)for i,l in enumerate(record["Pi"])for j,(p,q)in enumerate(l,1)if v(p)<v(q)]
assert len(polePi)==11
print("irreducible head factor gives three actual A row8 simple poles at columns 1,6,7 and 11 decoder poles")
first=[[],[Q(2,3)],[Q(1,4),Q(3,4)],[1,-3,4],[-1,6,-4,1],[0]*5,[-1,0,0,0,0,1]]
for r,a in zip(record["A"][:7],first,strict=True):
    for f,x in zip(r,a,strict=True):residue(f,x)

from functools import lru_cache
from math import prod
@lru_cache(None)
def sz(s):return 1+sum(map(sz,s))
@lru_cache(None)
def density(s):return sz(s)*prod(map(density,s))
@lru_cache(None)
def stage(s,i):
    return prod((sum(a*stage(q,j)for j,a in enumerate(first[i]))for q in s),start=Q(1))
def scaled(s,i):return (density(s)/Q(sz(s)))*stage(s,i)

l=()
edge=(l,);bush3=(l,l);chain3=(edge,);bush4=(l,l,l);chain4=(chain3,);leaf_chain3=(l,chain3)
L=[
    [(2,edge),(-Q(11,3),bush3),(Q(2,3),chain3),(1,bush4)],
    [(-2,chain4),(1,leaf_chain3)]
]
for i in range(7):
    for rr in L:
        assert sum(c*scaled(u,i)for c,u in rr)==0
rhs=[factor(sum(c*t**sz(u)/sz(u)for c,u in rr))for rr in L]
assert rhs==[t**2*(t-2)**2/4,t**4*(2*t-5)/10]
assert rhs[1].subs(t,2)==-Q(8,5)
print("all seven literal specialized source profiles satisfy two exact tests: t^2(t-2)^2/4 and t^4(2t-5)/10")
x,a,b,w,c1,c2,c3,c4,c5=symbols("x a b w c1 c2 c3 c4 c5")
f=x*(c1+c2*x+c3*x*x+c4*x**3+c5*x**4)
assert factor(1-w**3*(3*w*w-15*w+20)/16+(w-2)**3*(3*w*w+3*w+2)/16)==0
q=symbols("q")
G=(f/x).cancel()
con=f.subs(x,a)-w**3*(3*w*w-15*w+20)*f.subs(x,b)/16
sat=a*(G.subs(x,a)-q*w*w*(3*w*w-15*w+20)*f.subs(x,b)/16)
assert factor((con-sat).subs(w,q*a))==0
print("both original low pulls have exactly the explicit factor used in guarded saturation")
