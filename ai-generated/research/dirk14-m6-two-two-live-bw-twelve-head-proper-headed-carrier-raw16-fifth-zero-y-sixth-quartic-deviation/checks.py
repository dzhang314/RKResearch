"""Test the smaller discriminant support and the literal three primitive residuals."""
from pathlib import Path
from fractions import Fraction
from flint import fmpq_poly,fmpq,fmpz_poly,nmod_poly
from sympy import primerange, factorint
from math import prod
import json
from os import environ,pathsep
from sys import path
here=Path(__file__).resolve().parent
base=here.joinpath("PINNED.tsv").read_text().splitlines()[1].split("\t")[0]
roots=[Path(q) for q in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep)]
from hashlib import sha256
expected=here.joinpath("PINNED.tsv").read_text().splitlines()[1].split("\t")[1]
folder=next(q/base for q in roots if (q/base/"SHA256SUMS").exists() and sha256((q/base/"SHA256SUMS").read_bytes()).hexdigest()==expected)
path.append(str(folder))
import carrier as C
from local import reconstruct,pp
direct=C.direct
F=C.F
d,c1,b,a=(list(C.f[1:])+[C.Q()]*4)[:4]
if direct:
    disc=(4*(b**2-3*a*c1)*(c1**2-3*b*d)-(b*c1-9*a*d)**2)/3
else:
    disc=b**2*c1**2-4*a*c1**3-4*b**3*d-27*a**2*d**2+18*a*b*c1*d
T=3*(C.A-1)**2*C.W-(7*C.A*C.A-19*C.A+7)
G=C.A*(C.A-1)*(C.A+1)*(C.A-2)*(2*C.A-1)*C.W*(C.W+1)*T*C.mp(disc.b)
for val in (C.q2,C.d0,C.N,C.H,C.u,C.u-1,C.u-C.x,C.u-C.y,C.v,C.v-1,C.v-C.x,C.v-C.y,C.v-C.u,C.Bv,C.slope):
    G*=C.mp(val.a)*C.mp(val.b)
A=C.sat(C.mp(disc.a),G)
assert A.degrees()==(0,17,28)
hdir=Path(__file__).resolve().parent
support=[(list(map(int,cs)),e) for cs,e in json.loads((hdir/'support.json').read_text())]
N=prod((fmpz_poly(c)**e for c,e in support),start=fmpz_poly([1]))
assert N.degree()==459
def normalized(f):
    fs=f//f.content()
    return -fs if fs.leading_coefficient()<0 else fs
if not direct:
    val=C.wu(F.resultant(A,1));assert normalized(val)==N
else:
    # Independent exact specialization and univariate integer resultants.
    fr,ar=C.sparse_rows(F),C.sparse_rows(A)
    m,n=len(fr)-1,len(ar)-1
    degree_bound=m*int(A.degrees()[2])+n*int(F.degrees()[2])
    assert degree_bound==462
    scal=None
    for j in range(degree_bound+1):
        t=1000+j
        fg=fmpz_poly([p(t) for p in reversed(fr)])
        ag=fmpz_poly([p(t) for p in reversed(ar)])
        # The leading coefficients are explicitly nonzero at these points.
        assert (fg.degree(),ag.degree())==(m,n)
        v=fg.resultant(ag); expected=N(t)
        if scal is None:
            scal,rem=divmod(v,expected)
            assert scal and not rem
        assert v==scal*expected
print("Quartic continuation: single primitive discriminant, exact outer x-degree 459.")
factors={len(c)-1:c for c,e in support if len(c)-1>=4}
assert set(factors)=={6,102}
small_actual={tuple(c):e for c,e in support if len(c)-1<=3}
assert small_actual=={(0,1):2,(-5,6,-4,1):4,(5,-14,5):8,(-1,1):3,(1,-3,1):9,(1,-1,1):20,(1,1):25,(-1,2):23,(-2,1):42,(1,-4,1):76}
def irred(cs):
    n=len(cs)-1; possible=set(range(n+1))
    for q in primerange(37,101):
        pq=pp(q,cs)
        if pq.degree()!=n or pq.gcd(pq.derivative()).degree()!=0:continue
        degs=[]
        unit,fac=pq.factor()
        X=pp(q,[0,1])
        assert prod((a**e for a,e in fac),start=pp(q,[unit]))==pq
        for a,e in fac:
            d=a.degree()
            assert e==1 and pow(X,q**d,a)==X%a
            assert all((pow(X,q**(d//ell),a)-X).gcd(a).degree()==0 for ell in factorint(d))
            degs.append(d)
        assert sum(degs)==n
        reach={0}
        for k in degs:reach|={k+b for b in reach}
        possible&=reach
        if possible=={0,n}:return
    assert False,(n,possible)
for cs in factors.values():irred(cs)
print("Both remaining primitive rational x fields are irreducible by finite degree intersections.")
FF,AA=map(C.unpack,(F,A))
gaps=[C.unpack(C.mp(s.a)) for s in (C.v-C.x,C.v-1,C.u-C.y)]
rootrows=json.loads((hdir/'forbidden.json').read_text())
def qroot(d,c,f):
    n=max(j for i,j in d)
    values=[fmpq_poly([]) for _ in range(n+1)]
    x=fmpq_poly([0,1])
    powers=[fmpq_poly([1])]
    for _ in range(max(i for i,j in d)):powers.append(powers[-1]*x%f)
    for (i,j),v in d.items():values[j]+=powers[i]*v
    res=fmpq_poly([])
    for v in reversed(values):res=(res*c+v)%f
    return res
def residue(d,a,p):
    xs=[pow(a,j,p) for j in range(max(i for i,j in d)+1)]
    v=[0]*(max(j for i,j in d)+1)
    for (i,j),c in d.items():v[j]=(v[j]+xs[i]*(int(c)%p))%p
    return pp(p,v)
def wroot(n,p,a):
    f=pp(p,factors[n]);assert f.degree()==n and f(a)==0 and f.derivative()(a)!=0
    f,r=[residue(t,a,p) for t in (FF,AA)]
    assert f.degree()==8
    common=f.gcd(r)
    assert common.degree()==1
    return int(-common[0]/common[1])
mini={6:(43,15,0)}
for n,(p,a,i) in mini.items():
    cs=[Fraction(z) for z in rootrows[str(n)]]
    f=fmpq_poly(factors[n]);rr=fmpq_poly([fmpq(v.numerator,v.denominator) for v in cs])
    assert not any(qroot(pp0,rr,f) for pp0 in (FF,AA,gaps[i]))
    w=wroot(n,p,a)
    assert int(pp(p,[t.numerator*pow(t.denominator,-1,p) for t in cs])(a))==w
print("Degree-six field: unique exact root forces forbidden v=x.")
p,a,w=(61,39,59) if direct else (47,4,14)
assert wroot(102,p,a)==w
s0,s1,s2=reconstruct(p,a,w,direct)
assert [s.degree() for s in (s0,s1,s2)]==[2,2,2]
assert not s0.gcd(s1).gcd(s2).degree()
print("Degree-102 field: full fifth equation, unique integral w, and three true quadratics have no common sixth.")
print("The original sixth exterior ratio differs from the earlier anchored quartic.")
