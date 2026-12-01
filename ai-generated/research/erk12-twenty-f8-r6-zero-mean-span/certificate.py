"""Exact singular zero-mean quartic-span obstruction, no approximate equality."""
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import json
import sys
import sympy as S
from flint import arb
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"erk12-twenty-f8-r6-quartic"))
from eliminate import R as r, T as t, Q, G4, G5, q, g4, g5, interval_bins, three_predecessor

CENTERS=[
    (".079818011079",".252926940915",".483837076543",".721777916663",".910042541274","3.602959656743",5),
    (".064735612498",".219225022010",".442867970115",".688409063495",".895107620018","1.410956623036",4),
    (".068039944834",".225889274983",".450599002917",".694927069738",".898337823877","1.542502378533",2),
    ("-.542502378533",".101662176123",".305072930262",".549400997083",".774110725017",".931960055166",3),
    ("-.410956623036",".104892379982",".311590936505",".557132029885",".780774977990",".935264387502",1),
    ("-2.602959656743",".089957458726",".278222083337",".516162923457",".747073059085",".920181988921",0),
]
def S4(x):return x**2*(x-1)**2
def Sp(x):return 2*x*(x-1)*(2*x-1)

def symbolic():
    d=r+S4(r)/Sp(r)
    P=lambda x:S4(x)*(x-d)
    assert S.cancel(S.diff(P(t),t).subs(t,r))==0
    eps=-G5(Q(1))/(2*G4(Q(1)))
    assert eps==-Q(7,44)
    N=lambda x:(x-r)*G5(x)+eps*(G4(x)-G4(r)/G5(r)*G5(x))
    assert S.cancel(N(Q(0))+N(Q(1)))==0
    A,ad=S.factor(S.cancel(N(t)/(t-r))).as_numer_denom()
    B,bd=S.factor(S.cancel((G5(r)*P(t)-G5(t)*P(r))/(t-r))).as_numer_denom()
    assert (S.degree(A,t),S.degree(B,t))==(5,4)
    K=66*r**4-132*r**3+84*r*r-18*r+1
    assert S.expand(ad-33*(2*r-1)*K)==0
    assert S.expand(bd-264*(2*r-1))==0
    exc=2*r*r*(r-1)**2*(2*r-1)**4*K**4
    result=S.factor(S.resultant(A,B,t))
    F=S.Poly(S.cancel(result/exc),r,domain=S.ZZ)
    assert F.degree()==26 and F.is_irreducible
    assert S.expand(F.as_expr().subs(r,1-r)-F.as_expr())==0
    assert S.gcd(F.as_expr(),exc)==1
    hv=sha256(json.dumps(list(map(str,F.all_coeffs())),separators=(",",":")).encode()).hexdigest()
    assert hv=="5da1ea1404967e14c2bae965f53b2ce091eb065f4446c4c22500672df444c518"
    print("Symmetric irreducible degree-26 factor of the genuine second-clock resultant:",hv)
    return F

def real(F):
    iso=F.intervals(eps=Q(1,10**65))
    assert F.count_roots(-S.oo,S.oo)==len(iso)==len(CENTERS)==6
    for k,(((al,ah),multiplicity),(*mesh,tidx)) in enumerate(zip(iso,CENTERS,strict=True)):
        assert multiplicity==1 and al<ah and F.eval(al)*F.eval(ah)<0
        lo,hi=q(al),q(ah)
        a=arb((lo+hi)/2,(hi-lo)/2)
        assert a.contains(lo) and a.contains(hi)
        assert not g5(a).contains(0) and not Sp(a).contains(0)
        z=a-q("7/44")*g4(a)/g5(a)
        d=a+S4(a)/Sp(a)
        def nod(x):
            return (x-z)*g5(x)-q("7/44")*g4(x)
        def target(x):
            return g5(a)*S4(x)*(x-d)-g5(x)*S4(a)*(a-d)
        bins=interval_bins(mesh)
        assert all(nod(arb(lo))*nod(arb(hi))<0 for lo,hi,_ in bins)
        ys=[y for _,_,y in bins]
        assert all(not y.contains(0) and not (y-1).contains(0) and not g5(y).contains(0) for y in ys)
        first=[i for i,y in enumerate(ys)if y.contains(a)]
        assert len(first)==1 and first[0]!=tidx
        for i,y in enumerate(ys):
            if i not in (first[0],tidx):
                assert not target(y).contains(0)
        pool=[1-y for i,y in enumerate(ys) if i not in (first[0],tidx)]
        n=0
        for j,u in enumerate(pool):
            for i1,i2 in combinations((i for i in range(4) if i!=j),2):
                h=three_predecessor(u,pool[i1],pool[i2])
                assert h>q("43/10000") or h<q("-43/10000"),(k,j,i1,i2,h)
                n+=1
        assert n==12
        print(f"Root {k+1}/6: all six real clock boxes, unique possible second box {tidx+1}, twelve forbidden predecessor choices.")
    print("All 72 exact predecessor tests exceed 43/10000 in magnitude, including exterior phases.")

if __name__=="__main__":
    real(symbolic())
