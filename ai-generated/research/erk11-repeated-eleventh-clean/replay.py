"""Exact polynomial proof for either repeated eleventh clean clock."""
import argparse
from itertools import combinations
from math import gcd,lcm
from flint import fmpq_mpoly_ctx, fmpq_poly as P, fmpq as F

assert __debug__
parser=argparse.ArgumentParser()
parser.add_argument("--emit",action="store_true")
opt=parser.parse_args()
# Uniform degree-five endpoint reproducing polynomial. Check the entire
# moment representation, not just its constant term.
K0=P([36,-630,3360,-7560,7560,-2772])
K1=K0(P([1,-1]))
assert K1(0)==-6
assert all(sum(a/(i+j+1) for i,a in enumerate(K1))==1 for j in range(6))
print("Uniform degree-five endpoint model evaluates to -6 at the physical origin.")
C=fmpq_mpoly_ctx.get(("r","X"))
r,x=C.gens()
s=F(3,4)*r
Q=x*x-F(6,5)*r*x+F(3,10)*r*r
B=x*(x-r)*(x-s)*Q
def integral(p,j=0):
    d={}
    for (k,l),a in p.to_dict().items():
        d[k]=d.get(k,0)+a/(l+j+1)
    return P([d.get(i,0) for i in range(max(d)+1)])
def determinant(m):
    (a,b,c),(d,e,f),(g,h,i)=m
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
m=[integral((x-1)*B,j) for j in range(5)]
theta=[m[0]*m[j+1]-m[1]*m[j] for j in range(1,4)]
assert [z.degree() for z in theta]==[8,8,8]
m=[integral(B,j) for j in range(6)]
one=[determinant([m[j:j+3] for j in ix]) for ix in combinations(range(4),3)]
assert [z.degree() for z in one]==[12,12,12,12]
def integer_primitive(p):
    z=[int(x) for x in p.numer()]
    d=gcd(*z)
    return P([a//d for a in z])
def literal(p):
    assert all(int(a.denominator)==1 for a in p)
    return "["+", ".join(str(int(a.numerator)) for a in p)+"]"
for kind,group in (("theta",theta),("terminal",one)):
    P0,P1=map(integer_primitive,group[:2])
    g,a,b=P0.xgcd(P1)
    assert g==1
    D=lcm(*(int(z.denominator) for f in (a,b) for z in f))
    assert D>0 and P0*(D*a)+P1*(D*b)==D
    print(f"Repeated {kind}: first two degree-{P0.degree()} minors have exact gcd 1.")
    if opt.emit:
        print(f"LEAN {kind} BEGIN")
        for nm,val in zip(("f","g","a","b","k"),(P0,P1,D*a,D*b,P([D]))):
            print(f"def {kind}{nm} : List Int := {literal(val)}")
        print(f"LEAN {kind} END")
