#!/usr/bin/env python3
"""Universal characteristic-zero determinant and directed real root isolation."""
from fractions import Fraction
from itertools import combinations, product
from os import environ
from sys import argv

assert argv[1:] in ([], ["direct"])
direct = bool(argv[1:])
if direct:
    environ["SYMPY_GROUND_TYPES"] = "python"
import sympy as s  # rational sign and exact symbolic expression clearing

x,b,c,z = s.symbols("x b c z")
a = s.Integer(1)
e = a**3/6
ns = (a,b,c)
total, pair, vol = 1+b+c, b+c+b*c, b*c
p4 = s.prod(x-t for t in (0,*ns))
primitive = -s.integrate(p4,x)
xi = {t:primitive.subs(x,t)-primitive.subs(x,0) for t in ns}
delta = {t:s.prod(t-r for r in ns if r!=t) for t in ns}
li = {t:s.prod(z-r for r in ns if r!=t)/delta[t] for t in ns}
fa,fb,fc = 10*b*c-5*b-5*c+3, 3*b*b-5*b*c-5*b+10*c, 5*b*c-10*b-3*c*c+5*c
assert all(s.expand(xi[t]-f)==0 for t,f in zip(ns,(fa/60,b**3*fb/60,-c**3*fc/60)))
A,B,C = (s.factor(v) for v in (li[a]*xi[a]/e,li[b]*xi[b],li[c]*xi[c]))
D = A*x+B
U = (b**3/6-x)/(b-1)
db = b/2-U/b
l4 = lambda t: 3*x/2+(x*(b-s.Rational(1,2))+b**3*(b-2)/12)*(t-1)/(b-1)
hh = lambda t: x/2+(x*(db-s.Rational(1,2))+e*U)*(t-1)/(b-1)
M = (D*c*c/2,D*c**3/3-C*x,D*c**4/4-C*l4(c))
S = {}
for t in ns:
    u,v = (r for r in ns if r!=t)
    S[t] = s.factor((M[2]-(u+v)*M[1]+u*v*M[0])/(t*delta[t]))
# Independent defining moment tests of the three solved taps.
for k in (1,2,3):
    assert s.cancel(sum(t**k*S[t] for t in ns)-M[k-1])==0
P = e*S[a]*D+x*S[b]*D-C*x*S[c]+C*hh(c)*D
ka = (1-z)/2
kb = x*db*(b-z)+U*e*(1-z)
left = li[a]*C*x*D*ka+li[b]*C*D*kb+li[c]*(-D*(e*S[a]*(1-z)+x*S[b]*(b-z))+C*x*S[c]*(c-z))
F = {t:l4(z)-(total-t)*x for t in ns}
right = C*D*F[a]*e*(1-z)/delta[a]+C*D*F[b]*x*(b-z)/(b*delta[b])-C*C*x*F[c]*(c-z)/(c*delta[c])
Q = left-right
denp = 259200*b*(b-1)**3*(b-c)*(c-1)
denq = 43200*b*(b-1)**3*(b-c)**2*(c-1)**2
alias = (z-1)*(z-b)*(z-c)**2
pn,pd = s.factor(P).as_numer_denom()
qn,qd = s.factor(Q/alias).as_numer_denom()
assert s.expand(pd-denp)==0 and s.expand(qd-denq)==0
P,Q = (s.Poly(v,x,b,c,z,domain=s.ZZ) for v in (pn,qn))
assert len(P.terms())==334 and len(Q.terms())==206
assert (P.degree(x),Q.degree(x))==(3,3)
leadQ = -216*fa*(c-1)**2*c**3*(b-z)**3
assert s.Poly(Q.as_expr(),x).nth(3)==s.expand(leadQ)

def coeffs(S,T,U):
    return (3*S*T*U**2,
            U*(5*S*T**2-18*S**2*U-18*T*U),
            (S*T-18*U)*(2*T**2-9*S*U),
            -18*S**3*U+3*S**2*T**2+108*S*T*U-16*T**3-324*U**2)
# Construct the expected coefficient map by sparse integral products.
from sympy.polys.rings import ring
IZ,_x,_b,_c,_z=ring("x,b,c,z",s.ZZ)
_rr=sum(v*_z**k for k,v in enumerate(coeffs(1+_b+_c,_b+_c+_b*_c,_b*_c)))
expected=s.Poly.from_dict(dict(60466176*IZ.from_expr(fa)*IZ.from_expr(fb)*IZ.from_expr(fc)**4
                              *(_z-1)**6*(_b-_z)**6*(_b-1)**9
                              *_b**17*_c**20*_rr**2),x,b,c,z,domain=s.ZZ)
assert len(expected.terms()) == 7698
if not direct:
    from flint import fmpz_mpoly_ctx
    ctx=fmpz_mpoly_ctx.get(("x","b","c","z"),ordering="lex")
    def fl(v): return ctx.from_dict({m:int(k) for m,k in v.terms()})
    assert fl(P).resultant(fl(Q),0)==fl(expected)
else:
    # Independent division-free signed subset determinant, pure standard-library integers.
    # Use one base digit per exponent: multiplication of six entries cannot carry.
    base=128
    def pack(i,j,k): return i+base*j+base*base*k
    def arrays(poly):
        out=[{} for i in range(4)]
        for (i,j,k,l),v in poly.terms():
            assert max(j,k,l)*6<base
            out[3-i][pack(j,k,l)]=int(v)
        return out
    pa,qa = arrays(P),arrays(Q)
    mat=[[{}]*k+a+[{}]*(2-k) for a in (pa,qa) for k in range(3)]
    dp=[{0:1}]+[None]*63
    for mask in range(1,64):
        rr=mask.bit_count()-1
        bits=[j for j in range(6) if mask>>j&1]
        dst={}
        for pos,j in enumerate(bits):
            u,v=mat[rr][j],dp[mask^(1<<j)]
            sg=(-1)**(rr-pos)
            for k,t in u.items():
                t*=sg
                for l,w in v.items():
                    dst[k+l]=dst.get(k+l,0)+t*w
        dp[mask]={k:v for k,v in dst.items() if v}
    exp={}
    for (i,j,k,l),v in expected.terms():
        assert i==0 and max(j,k,l)<base
        exp[pack(j,k,l)]=int(v)
    assert dp[-1]==exp
print("exact padded cubic Sylvester determinant: 7698 terms; complete symmetric cubic-square identity")
print("three primitive guard factors and a cubic coefficient guard on the other true gate")

# No floating input or evaluation below. Six disjoint sign changes force all fixed real roots.
class Box:
    def __init__(self,l,h=None):
        self.l=Fraction(l)
        self.h=Fraction(h) if h is not None else self.l
        assert self.l<=self.h
    @staticmethod
    def get(x): return x if isinstance(x,Box) else Box(x)
    def __add__(self,r):
        r=Box.get(r);return Box(self.l+r.l,self.h+r.h)
    __radd__=__add__
    def __neg__(self): return Box(-self.h,-self.l)
    def __sub__(self,r):return self+-Box.get(r)
    def __rsub__(self,r):return Box.get(r)+-self
    def __mul__(self,r):
        r=Box.get(r);q=tuple(a*b for a,b in product((self.l,self.h),(r.l,r.h)))
        return Box(min(q),max(q))
    __rmul__=__mul__
    def __pow__(self,n):
        assert n>=0
        y=Box(1)
        for _ in range(n): y=y*self
        return y
    def sign(self):
        if self.l>0:return 1
        if self.h<0:return -1
        raise AssertionError("unresolved sign")
def at(cs,x):
    y=0
    for v in reversed(cs): y=y*x+v
    return y
D6=(1,-27,225,-825,1485,-1287,429)
seeds=(64129925745196692,204149909283428848,395350391048760565,
       604649608951239434,795850090716571151,935870074254803307)
roots=tuple(Box(Fraction(t,10**18),Fraction(t+1,10**18)) for t in seeds)
assert all(0<r.l<r.h<1 and at(D6,r.l)*at(D6,r.h)<0 for r in roots)
assert all(roots[i].h<roots[i+1].l for i in range(5))
for i,j in combinations(range(6),2):
    assert (2*roots[i]-roots[j]).sign() in (-1,1)
    assert (2*roots[j]-roots[i]).sign() in (-1,1)
S,T,U = s.symbols("S T U")
cf = coeffs(S,T,U)
r0,r1,r2,r3=cf
def disc_direct(v):
    d,c,b,a = v
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d
def disc_fact(S,T,U):
    return -4*U**2*(18*U*T-9*U*S**2+T**2*S)**3*(
        324*U**3+216*U**2*T*S-144*U**2*S**3-2*U*T**3+24*U*T**2*S**2-T**4*S)
assert s.expand(disc_direct(cf)-disc_fact(S,T,U))==0
brackets=((703542,), (526215,), (521274,), (521243,), (590083,),
          (1049966,), (2084920,), (745297,), (911170,), (884081,),
          (361931,), (371068,), (374398,), (761415,), (986943,),
          (887140,), (524552,), (532168,), (700344,), (704107,834635,876151))
trips=tuple(combinations(range(6),3))
assert len(trips)==len(brackets)==20
all_brackets=[]
for ijk,ints in zip(trips,brackets,strict=True):
    a,b,c=(roots[i] for i in ijk)
    S,T,U=a+b+c,a*b+a*c+b*c,a*b*c
    cf=coeffs(S,T,U)
    assert cf[3].sign()==-1
    assert cf[0].sign()==1
    d=(disc_direct(cf) if direct else disc_fact(S,T,U)).sign()
    assert len(ints)==(3 if d==1 else 1)
    for i in ints:
        l,h=(Fraction(k,10**6) for k in (i,i+1))
        assert (at(cf,l).sign()*at(cf,h).sign())==-1
        assert not any(l<=v.h and v.l<=h for v in roots) and not(l<=1<=h or l<=0<=h)
        all_brackets.append((l,h))
    print(*ijk,"real root lower bracket(s) in millionths:",*ints)
assert len(all_brackets)==22 and len(set(all_brackets))==22
print("six exact proper root isolations; no half ratio; twenty symmetric triples; 22 disjoint rational brackets")
