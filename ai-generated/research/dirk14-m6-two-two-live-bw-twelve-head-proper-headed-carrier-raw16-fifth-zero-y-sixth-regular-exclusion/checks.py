"""Verify the complete guarded exact projection and physical sixth fibres."""
from pathlib import Path
from fractions import Fraction
from math import prod
from flint import fmpq_poly,fmpq,fmpz_poly
from sympy import primerange,factorint
import json,sys

# Whole-degree candidate polynomials have large integer coefficients.
if hasattr(sys,'set_int_max_str_digits'):
    sys.set_int_max_str_digits(0)
import project as C
from local import pp,primitives
direct=C.direct
F,A1,C1=C.projection()
print("Both original quartics have the exact guarded projection of bidegree (131,73).",flush=True)

here=Path(__file__).resolve().parent
support=[(list(map(int,cs)),e) for cs,e in json.loads((here/'support.json').read_text())]
norm=prod((fmpz_poly(cs)**e for cs,e in support),start=fmpz_poly([1]))
assert norm.degree()==2022
small={(0,1):19,(-5,6,-4,1):14,(-1,1):23,(1,-3,1):34,(5,-14,5):64,(1,-1,1):88,
       (1,1):130,(-1,2):141,(-2,1):204,(1,-4,1):360}
assert {tuple(cs):e for cs,e in support if len(cs)<=4}==small
others={(len(cs)-1,cs[-1]):cs for cs,e in support if len(cs)>=5}
assert sorted(k[0] for k in others)==[4,6,6,12,39,40,156]
assert {n for n,k in others}=={4,6,12,39,40,156}
if not direct:
    val=C.wu(F.resultant(A1,1))
    q,r=divmod(val,norm)
    assert q.degree()==0 and not r
else:
    ff,aa=C.sparse_rows(F),C.sparse_rows(A1)
    m,n=len(ff)-1,len(aa)-1
    degree_bound=m*int(A1.degrees()[2])+n*int(F.degrees()[2]); assert degree_bound==2070
    c=None
    for j in range(degree_bound+1):
        t=1000+j
        p=fmpz_poly([g(t) for g in reversed(ff)]); q=fmpz_poly([g(t) for g in reversed(aa)])
        assert p.degree()==m and q.degree()==n
        v=p.resultant(q)
        if c is None:
            c,r=divmod(v,norm(t)); assert c and not r
        assert v==c*norm(t)
print("Exact whole outer resultant: x-degree 2022, explicit complete primitive factor coverage.",flush=True)

def irreducible(cs):
    n=len(cs)-1
    possible=set(range(n+1))
    for p0 in primerange(37,101):
        p=int(p0); f=pp(p,cs)
        if f.degree()!=n or f.gcd(f.derivative()).degree()!=0:continue
        X=pp(p,[0,1])
        unit,factors=f.factor()
        assert prod((v**r for v,r in factors),start=pp(p,[unit]))==f
        subset={0}
        for v,r in factors:
            d=v.degree()
            assert r==1 and pow(X,p**d,v)==X%v
            assert all(((pow(X,p**(d//l),v)-X).gcd(v).degree()==0) for l in factorint(d))
            subset|={d+k for k in subset}
        possible&=subset
        if possible=={0,n}:return True
    return False
assert all(irreducible(cs) for cs in others.values())
print("All seven retained x fields are irreducible by exact finite degree intersections.",flush=True)

FF,AA=map(C.unpack,(F,A1))
def res(tab,a,p):
    xp=[pow(a,j,p) for j in range(max(i for i,j in tab)+1)]
    c=[0]*(max(j for i,j in tab)+1)
    for (i,j),v in tab.items():c[j]=(c[j]+xp[i]*(int(v)%p))%p
    return pp(p,c)
def check_place(cs,p,a,w):
    f=pp(p,cs)
    assert f.degree()==len(cs)-1 and f(a)==0 and f.derivative()(a)!=0
    h=res(FF,a,p)
    assert h.degree()==8
    common=h.gcd(res(AA,a,p))
    assert common.degree()==1 and common(w)==0

def rational(q):
    r=Fraction(q)
    return fmpq(r.numerator,r.denominator)
Z,O,X=fmpq_poly(),fmpq_poly([1]),fmpq_poly([0,1])
def evaluator(f,g):
    xx,ww=[O],[O]
    def evaluate(t):
        for _ in range(len(xx),1+max(i for i,j in t)):xx.append(xx[-1]*X%f)
        for _ in range(len(ww),1+max(j for i,j in t)):ww.append(ww[-1]*g%f)
        return sum((xx[i]*ww[j]*c for (i,j),c in t.items()),start=Z)%f
    return evaluate
def numerator(x):
    return C.unpack(C.mp(x.a))
low=json.loads((here/'lowroots.json').read_text())
assert len(low)==4
ldp={
 (4,43):((61,23,47),(97,81,35)),
 (6,360):((53,25,48),(61,52,57)),
 (6,3):((43,15,24),(53,47,18)),
 (12,18519):((67,41,7),(71,60,20))}
for pair,places in ldp.items():
    cs=others[pair]; p,a,b=places[direct]
    check_place(cs,p,a,b)
    r=low[','.join(map(str,cs))]
    w=fmpq_poly([rational(t) for t in r['w']]); x=fmpq_poly(cs)
    ev=evaluator(x,w)
    assert not ev(FF) and not ev(AA)
    if pair[0]!=12:
        g={(4,43):C.u-C.y,(6,360):C.N,(6,3):C.v-C.x}[pair]
        assert not ev(numerator(g))
    else:
        vnum=ev(numerator(C.v)); vden=ev(C.unpack(C.mp(C.v.b)))
        h,j,_=vden.xgcd(x);assert h==O
        v=vnum*j%x
        u=[ev(C.unpack(C.zcoef(C1,k))) for k in range(5)]
        assert not u[4] and not u[3] and u[2]
        assert u[1]==(-2*v*u[2])%x and u[0]==(v*v*u[2])%x

print("Four exact earlier common roots: forbidden u=y, N=0, v=x; or a nonzero quartic specialization proportional to (Z-v)^2.",flush=True)
hdp={39:((41,13,39),(47,40,8)),40:((59,45,20),(71,68,20)),156:((61,38,20),(71,38,62))}
for d,places in hdp.items():
    p,a,b=places[direct]
    cs=next(cs for (deg,l),cs in others.items() if deg==d)
    check_place(cs,p,a,b)
    e1,e2,e3,g1=primitives(p,a,b,direct)
    assert e1.degree()==4 and e3.degree()==4 and g1.degree()==7
    h=e1.gcd(e3); assert h.degree()==1
    h=h.gcd(e2); assert h.degree()==int(d!=156)
    assert h.gcd(g1).degree()==0
print("Degrees 39 and 40: original three crosses plus the true Q=1 equation exclude the common sixth; degree 156: third cross suffices.",flush=True)
print("No genuine sixth can occur in the stated real width-19 proper-headed raw16 chart with both original fifth zeros.",flush=True)
