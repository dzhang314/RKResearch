#!/usr/bin/env python3
"""Exact Q=1 real scalar control; no RK tableau is asserted. Requires SymPy."""
import sympy as s
x = s.Symbol("X")
L = 42*x**4-84*x**3+56*x**2-14*x+1
H = x*L
fixed = [-3,-2,-1,2,3,4]
A = s.prod(x-a for a in fixed)
lam = s.Rational(1,10000)
B = (L/42 - 30*lam*s.rem((1-x)**2*s.diff(H,x)*s.invert(A,L,x),L,x)).expand()
D = (A*B).expand()
assert s.degree(D,x)==10 and s.LC(s.Poly(D,x))==1
assert s.gcd(D,H)==1 and s.gcd(D,s.diff(D,x))==1
assert s.rem(D+30*lam*(1-x)**2*s.diff(H,x),L,x)==0
# Four disjoint rational sign changes of the monic quartic.
for i,j in [(11,12),(35,36),(64,65),(88,89)]:
    assert B.subs(x,s.Rational(i,100))*B.subs(x,s.Rational(j,100)) < 0
b0 = 1/s.Integer(30) + lam/D.subs(x,0)
assert b0 == s.Rational(15617370812273,468931868440320)

# Sum f(x_i)/D'(x_i) is the top coefficient of f mod D. The ten
# literal weights are lam/[H(x_i) D'(x_i)] and p_i=H(x_i).
def residue(f):
    a,b=s.fraction(s.cancel(f))
    return s.Poly(s.rem(a*s.invert(b,D,x),D,x),x).nth(9)
for k in range(10):
    assert (b0 if k==0 else 0) + s.Rational(1,30) + lam*residue(x**k/H) == s.Rational(1,k+1)
for k in range(9):
    assert lam*residue(x**k)==0
for k in range(4):
    assert lam*residue(H*x**k)==0
print("ten real simple middle clocks; b1 =",b0)
print("exact ordinary moments 0..9, bp moments 0..8, bp^2 moments 0..3: pass")

def bank(known,orient,low=False):
    fw=orient=="forward"
    if fw:
        assert not low
        degree,ellDegree,outputDegree=4,1,2
        profile=H
    elif low:
        degree,ellDegree,outputDegree=2,0,1
        profile=L
    else:
        degree,ellDegree,outputDegree=3,1,2
        profile=L
    hs=[x**i for i in range(1,degree+1)]
    ell=[x**i for i in range(ellDegree+1)]
    inputs=hs+[g*profile for g in ell]
    knots=s.Matrix([[a.subs(x,t) for a in inputs] for t in known])
    kernels=knots.nullspace()
    residuals=[]
    for k in kernels:
        h=sum(a*b for a,b in zip(k,hs))
        target=s.integrate(h,(x,0,x))
        if fw:
            target=s.cancel(target/x)
        m=s.interpolate([(a,target.subs(x,a)/L.subs(x,a)) for a in known[:outputDegree+1]],x)
        f=(target-L*m).expand()
        for a in known:
            if f.subs(x,a)!=0:
                return []  # the known history itself is impossible
        quotient,remainder=s.div(f,s.prod(x-t for t in known),x)
        assert remainder==0
        residuals.append(s.Poly(quotient,x).clear_denoms()[1].primitive()[1].as_expr())
    return residuals

F=bank([-3,-2,-1],"forward")
assert len(F)==3 and s.gcd_list(F)==1
assert F[0]==3815194320*x**3-11358747330*x*x+27952797690*x+92343631
assert F[1]==-38977698060*x**3+128478695244*x*x-267438667752*x-952526545
assert s.gcd(F[0],F[1])==1
print("no physical stage-7 clock after -3,-2,-1: exact gcd =",s.gcd_list(F))
# In reflected coordinates the same scalar control permits first choices
# y=4,3 (physical c=-3,-2); even the next candidate y=2 fails the
# paid three-clock reverse test.
R=bank([4,3],"reverse",low=True)
assert len(R)==1 and R[0].subs(x,2)!=0
print("reflected low-bank residual at y=2 after 4,3:", R[0].subs(x,2))
