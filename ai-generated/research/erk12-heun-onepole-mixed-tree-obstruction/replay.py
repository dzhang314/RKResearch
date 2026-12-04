#!/usr/bin/env python3
"""Exact all-q mixed-tree veto: two size-five minors and one size-six coefficient."""
from hashlib import sha256
from pathlib import Path
from math import prod
import contextlib, io, runpy, sys

base=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent.parent/"erk12-f3-heun-reverse-cofactor-order10"
pins=[
    ("reverse-xsing.py","4c33f981842f6c324ecd3b9e39b66947d15a8d03f0af286f78a3b3f14431e6bf"),
    ("reverse-cont5-native.py","c5284cde781a2fcbfea3532d165c0a72032027261b7c8c661f7ed3c2ef601616"),
]
for name,digest in pins:
    assert sha256((base/name).read_bytes()).hexdigest()==digest
with contextlib.redirect_stdout(io.StringIO()):
    k=runpy.run_path(str(base/"reverse-cont5-native.py"))
globals().update({a:b for a,b in k.items()if not a.startswith("__")})

def det3(M):
    return sum((M[0][i]*(M[1][(i+1)%3]*M[2][(i+2)%3]
            -M[1][(i+2)%3]*M[2][(i+1)%3])for i in range(3)),U0)

f5=list(trees(5))
Ms=[[Zco[f5[i]]for i in ii]for ii in [(0,2,5),(0,2,7)]]
m0,m1=[det3(M)for M in Ms]
assert m0.degree()==m1.degree()==1 and m0.gcd(m1).degree()==0
print("Actual size-five cofactor minors on (0,2,5) and (0,2,7): coprime affine, so rank three for every q.",flush=True)

t=trees(6)[0]
assert t== ((),(),(),(),())
prof=fprof(t)
S0=[prof[i+3]-dotE(DF(u),prof[:3])for i,u in enumerate(T5)]
assert all(prof[i+3]==(e1-u)**5 for i,u in enumerate(T5))
Bv=[[(inj(B8[i][j].rep.nth(0)),inj(B8[i][j].rep.nth(1)))for j in range(5)]+[(e0,e0)]for i in range(5)]
Bv.append(V5free+[(e0,e0)])
quartic=e0
linear=e0
for i,u in enumerate(T5[1:],1):
    b0,b1=zip(*Bv[i])
    P=dotE(IF(u),prof[:3])-(e1-u)**6/6+dotE(b0,S0)
    assert f5W(u)!=e0
    den=f5W(u)*prod(u-v for j,v in enumerate(T5[1:],1)if i!=j)
    quartic+=P/den
    linear+=dotE(b1,S0)/den
assert quartic!=e0 and linear==e0
print("Actual size-six bush: five-site cofactor quartic is independent of q and nonzero in the prefix field.",flush=True)

# Constant q_2: exact first-six ordinary interpolation numerators.
# Reuse the literal six-input interpolation of the same pinned prefix.
E.exquo=lambda u,v:u/v
E.quo=lambda u,v:u/v
s6=S.symbols("s6")
def ep(*cs):
    return S.Poly.from_dict({(i,):c for i,c in enumerate(cs)},s6,domain=E)
zpoly,onepoly,X=ep(e0),ep(e1),ep(e0,e1)
x1=onepoly-X
jp=((2*X-onepoly)*(66*X**4-132*X**3+84*X**2-18*X+onepoly)).mul_ground(e1/132)
dr=X-ep(Re)
early=T5[1:]
h5=prod(X-ep(v)for v in early)
j0=(-x1**2*(2*X+onepoly)).mul_ground(e1/6)
j1=(-x1**2*(3*X**2+2*X+onepoly)).mul_ground(e1/12)
j2=(-x1**3*(onepoly+X)).mul_ground(e1/12)
idp=[x1-(x1**2).mul_ground(e1/2),(x1**2).mul_ground(3*e1/2)-x1**3,x1**3-x1**2]
def lag(ns,vals):
    return sum(((prod((X-ep(u)).mul_ground(e1/(v-u))for u in ns if u!=v)).mul_ground(c)
                for v,c in zip(ns,vals)),zpoly)
def pairsum(coeffs,rows):
    return tuple(sum((p.mul_ground(c)for c,p in zip(coeffs,row)),zpoly)for row in zip(*rows))
def aff(p):return tuple(inj(p.rep.nth(j))for j in (0,1))
up=lag(T5[1:3],[inj(Uvec[i].rep.nth(0))/f5W(T5[i])for i in (1,2)])*jp
targets=[(j0*dr,zpoly),(j1*dr,zpoly),(j2*dr+up,zpoly)]
for t5 in f5:
    old5=fprof(t5)[:3]
    pure=(x1**5).mul_ground(e1/5)-sum((f.mul_ground(c)for f,c in zip(idp,old5)),zpoly)
    zcoef=[lag(T5[1:4],vals)for vals in zip(*(aff(p)for p in Zco[t5]))]
    targets.append((pure*dr+zcoef[0]*jp,zcoef[1]*jp))
b6=[pairsum(row,[targets[j]for j in J])for row in N6]
etas=[]
for idx in (0,7):
    t6=trees(6)[idx]
    assert len(t6)>1 and max(map(n,t6))<=4
    profile=fprof(t6)
    source=[profile[i+3]-dotE(DF(u),profile[:3])for i,u in enumerate(T5)]
    e6=[]
    for i,u in enumerate(early,1):
        a,b=zip(*Bv[i])
        err=dotE(IF(u),profile[:3])-(e1-u)**6/6+dotE(a,source)
        e6.append((err/f5W(u),dotE(b,source)/f5W(u)))
    f0,f1=[lag(early,vals)for vals in zip(*e6)]
    pp=(sum((p.mul_ground(c)for p,c in zip(idp,profile[:3])),zpoly)
                      -(x1**6).mul_ground(e1/6))*dr
    g0,g1=pairsum(source,b6)
    eta=(pp+g0-jp*f0).exquo(h5)
    deriv=(g1-jp*f1).exquo(h5)
    assert eta.degree()==4 and deriv.is_zero
    etas.append(eta)
print("Constant q_2: the literal sixth-row numerators for size-six columns 0 and 7 are q-free quartics.",flush=True)

prime,yr,vr=167,70,117
def qmod(t):return int(t.numerator)*pow(int(t.denominator)%prime,-1,prime)%prime
def hor(cs,u):
    x=0
    for t in cs:x=(x*u+t)%prime
    return x
def amod(v):return hor([qmod(q)for q in v.to_list()],yr)
def emod(v):return hor([amod(c)for c in v.rep.to_list()],vr)
assert hor([qmod(v)for v in ff.monic().all_coeffs()],yr)==0
assert hor([amod(v)for v in G5.rep.to_list()],vr)==0
cs=[[emod(v)for v in m.rep.to_list()]for m in etas]
want=[[-20,63,-6,-63,39],[20,40,-22,-42,63]]
assert cs==[[x%prime for x in w]for w in want]
assert all(c[0]%prime for c in cs)
polys=[S.Poly.from_list(c,s6,modulus=prime)for c in cs]
assert polys[0].resultant(polys[1])%prime==128
print("Exact residue (167,70,117): quartics [-20,63,-6,-63,39] and [20,40,-22,-42,63]; resultant 128.",flush=True)
