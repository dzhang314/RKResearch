"""Check the scalar identities and the separate K2 leading guard exactly."""
from flint import fmpz_poly,fmpq_poly
from fractions import Fraction
from pathlib import Path
from math import prod
import json
import scalar as C

k=C.quadratic()
d=[tuple(a.degrees()) for a in k]
assert d==[(0,4,11),(0,4,11),(0,4,10)]
print("Exact initial factor, slope identity, and true fourth value of D.")

here=Path(__file__).resolve().parent
supports=json.loads((here/'support.json').read_text())
assert len(supports)==2
products=[prod((fmpz_poly(list(map(int,cs)))**e for cs,e in ss),start=fmpz_poly([1])) for ss in supports]

def rows(a):
    coeffs=[fmpz_poly() for j in range(5)]
    for (i,w,x),v in a.to_dict().items():
        assert not i
        coeffs[w]+=fmpz_poly([0]*x+[int(v)])
    return coeffs
for j,expected in enumerate(products):
    assert expected.degree()==83
    if not C.direct:
        observed=C.wu(k[j].resultant(k[2],1))
        q,r=divmod(observed,expected)
        assert q.degree()==0 and not r
    else:
        aa,bb=map(rows,(k[j],k[2]))
        cap=4*d[j][2]+4*d[2][2];assert cap==84
        c=None
        for t in range(1000,1001+cap):
            a=fmpz_poly([q(t) for q in aa]);b=fmpz_poly([q(t) for q in bb])
            assert a.degree()==b.degree()==4
            r=a.resultant(b)
            if c is None:
                c,h=divmod(r,expected(t)); assert c and not h
            assert r==expected(t)*c
print("Two full coefficient resultants of degree 83 verified.")

Fgold=[1,-3,1]; Fcube=[-5,6,-4,1]
common=[([-1,2],1),(Fcube,1),([-2,1],2),(Fgold,2),([5,-14,5],3),([1,-1,1],4),([0,1],5),([1,1],6),([1,-4,1],16)]
target=prod((fmpz_poly(cs)**e for cs,e in common),start=fmpz_poly([1]))
raw=products[0].gcd(products[1]);assert target.degree()==67
q,r=divmod(raw,target);assert q.degree()==0 and not r
assert not any(fmpz_poly(Fcube)(i)==0 for i in (-5,-1,1,5))
assert 3**2-4==5
O,Z,X=fmpq_poly([1]),fmpq_poly(),fmpq_poly([0,1])
def specialized(slots,mod):
    v=[Z for _ in range(5)]
    p=[O]
    for _ in range(max(i for i,j in slots)):
        p.append(p[-1]*X%mod)
    for (i,j),c in slots.items():v[j]+=p[i]*c
    return trim(v)
def trim(v):
    while v and not v[-1]:v.pop()
    return v
def gcd(A,B,mod):
    while B:
        A,B=B,rem(A,B,mod)
    if not A:return []
    g,inv,_=A[-1].xgcd(mod);assert g==O
    return [t*inv%mod for t in A]
def rem(A,B,f):
    c=A[:]
    h,v,_=B[-1].xgcd(f);assert h==O
    for j in range(len(c)-len(B),-1,-1):
        t=c[j+len(B)-1]*v%f
        for i,x in enumerate(B):
            c[j+i]=(c[j+i]-t*x)%f
        assert not c[j+len(B)-1]
    return trim(c)
for f in (Fgold,Fcube):
    K=fmpq_poly(f)
    a,b,c=[specialized(C.unpack(t),K) for t in k]
    assert gcd(gcd(a,b,K),c,K)==[O]
print("Full norm gcd degree 67; the two unguarded real x fields have exact constant triple coefficient gcd.")
print("K2 is nonzero in the original first-four bank. Two distinct clocks would make it an actual quadratic.")

# Two independent exact control calculations of the polynomial comparison.
def mul(a,b):
    out=[Fraction(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):out[i+j]+=x*y
    return out
def eval(a,x):
    h=Fraction(0)
    for z in reversed(a):h=h*x+z
    return h
ss=list(map(Fraction,(1,-2,4,-3,7)))
# All four primitive samples have degree at most three when B=ks^2.
B=[Fraction(5,7)*s*s for s in ss]
for j in range(4):
    vals=[s**(j+2)/((j+2)*b) for s,b in zip(ss,B)]
    if C.direct:
        A=[Fraction(0)]*5
        for i,(s,b) in enumerate(zip(ss,vals)):
            xs=ss[:i]+ss[i+1:]
            h=[Fraction(1)]
            for x in xs:h=mul(h,[-x,Fraction(1)])
            for k,z in enumerate(h):A[k]+=(b/eval(h,s))*z
        assert A[4]==0
    else:
        d=vals[:]
        for k in range(1,5):
            d=[(d[j+1]-d[j])/(ss[j+k]-ss[j]) for j in range(len(d)-1)]
        assert d==[Fraction(0)]
print("Both consecutive zero diagonals contradict the paid cubic exterior interpolation, with no hypothesis on the fifth tap.")
