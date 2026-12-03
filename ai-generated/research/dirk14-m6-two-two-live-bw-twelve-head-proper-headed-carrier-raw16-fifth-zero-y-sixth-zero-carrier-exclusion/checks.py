"""Certify the outer support over Z and test complete genuine sixth fibres."""
from pathlib import Path
from fractions import Fraction
from flint import fmpq_poly,fmpq,fmpz_poly,nmod_poly
from sympy import primerange, factorint
from math import prod
import json
import carrier as C
from local import reconstruct,pp
direct=C.direct
F,A=C.projection()
hdir=Path(__file__).resolve().parent
support=[(list(map(int,cs)),e) for cs,e in json.loads((hdir/'support.json').read_text())]
N=prod((fmpz_poly(c)**e for c,e in support),start=fmpz_poly([1]))
assert N.degree()==2256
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
    assert degree_bound==2280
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
print("Exact single carrier projection: x-degree 2256, full nominal outer determinant checked.")
factors={len(c)-1:c for c,e in support if len(c)-1>=4}
assert set(factors)=={4,6,14,48,51,59,60,233}
small_actual={tuple(c):e for c,e in support if len(c)-1<=3}
assert small_actual=={(0,1):12,(-5,6,-4,1):5,(5,-14,5):36,(-1,1):40,(1,-3,1):56,(1,-1,1):102,(1,1):112,(-1,2):197,(-2,1):225,(1,-4,1):352}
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
print("All eight remaining primitive rational x fields are irreducible by finite degree intersections.")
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
mini={6:(43,15,0),14:(37,9,1),4:(61,23,2)}
for n,(p,a,i) in mini.items():
    cs=[Fraction(z) for z in rootrows[str(n)]]
    f=fmpq_poly(factors[n]);rr=fmpq_poly([fmpq(v.numerator,v.denominator) for v in cs])
    assert not any(qroot(pp0,rr,f) for pp0 in (FF,AA,gaps[i]))
    w=wroot(n,p,a)
    assert int(pp(p,[t.numerator*pow(t.denominator,-1,p) for t in cs])(a))==w
print("Degrees 6,14,4: exact original w roots and forbidden v=x, v=1, u=y; no other carrier roots.")
pairs={48:((47,26,15,1),(59,4,55,1)),51:((59,15,26,1),(67,64,30,1)),
       59:((37,5,16,2),(41,35,37,1)),60:((37,5,16,2),(59,7,50,1)),
       233:((37,15,1,1),(43,5,35,1))}
for n,ab in pairs.items():
    p,a,w,j=ab[direct]
    assert wroot(n,p,a)==w
    J,V,H=reconstruct(p,a,w,direct)
    assert J.degree()==4 and J.leading_coefficient()*42==1
    h=J.gcd(V)
    assert h.degree()==j and h.gcd(H).degree()==0
print("Degrees 48,51,59,60,233: full F; unique integral w residue; degree-four original J_P and divided cross give empty z fibre.")
print("No genuine sixth has a zero carrier bracket in the guarded real fifth-zero chart.")
