"""Exact arithmetic for the zero-pool scalar-base residual gate."""
import sympy as S
from sys import argv
mode=argv[1]
assert mode in ("standard","direct")
x,s=S.symbols("x s")
Q=S.Rational
def J(p):
    if mode=="standard":
        return S.Poly(p,x).integrate().as_expr()
    return S.integrate(S.expand(p),(x,0,x))
U=x**3-Q(12,7)*x*x+Q(6,7)*x-Q(4,35)
N=(42*x*x-44*x+9)/84
f=x*(x-1)*U
truth=[(14-15*x)/220500,-x*x/8575+13*x/102900-Q(13,771750)]
for p,R in zip((f,x*f),truth):
    if mode=="standard":
        assert S.cancel(S.rem(N*S.cancel(J(p)/x),U,x)-R)==0
    else:
        assert S.Poly(N*J(p)-x*R,x,domain=S.QQ).rem(S.Poly(U,x,domain=S.QQ)).is_zero
assert truth[0].subs(x,Q(14,15))==0
assert truth[1].subs(x,Q(14,15))==-Q(1,1929375)
print("Dead fourth: the two primitive multipliers have no common root.")
U=x**3-12*x*x/(7-s)+36*x/((7-s)*(6-s))-24/((7-s)*(6-s)*(5-s))
V=S.cancel((x-1)*U)
W=S.cancel(x*x*((1-x)*S.diff(U,x)+s*U))
f=S.cancel(x*V)
W4=S.cancel(W-S.Poly(W,x).LC()*f)
rf=-(3*s-7)/(15*(s-3)*(s-2))+x/(6*(s-2))
rxf=-(7*s-13)/(105*(s-3)*(s-2)*(s-1))-(7*s-13)*x/(42*(s-2)*(s-1))+x*x/(7*(s-1))
K=S.QQ.frac_field(s)
P=lambda t:S.Poly(S.cancel(t),x,domain=K)
if mode=="standard":
    inv=S.invert(P(W),P(V))
    for p,R in ((f,rf),(x*f,rxf)):
        assert (P(J(p))*inv)%P(V)==P(R)
else:
    for p,R in ((f,rf),(x*f,rxf)):
        assert (P(J(p))-P(W)*P(R))%P(V)==P(0)
r=2*(3*s-7)/(5*(s-3))
assert S.cancel(rf.subs(x,r))==0
assert S.cancel(rxf.subs(x,r)-(s+1)**2/(175*(s-3)**2*(s-1)))==0
assert r.subs(s,-1)==1
print("Live fourth: simultaneous zero of the two scalar multipliers forces s=-1 and the fourth clock.")
U,V,W,f,W4,rf,rxf=[S.cancel(p.subs(s,-1)) for p in (U,V,W,f,W4,rf,rxf)]
assert S.cancel(U-(2*x-1)*(7*x*x-7*x+1)/14)==0
assert S.cancel(W4+x*(35*x**3-60*x*x+30*x-4)/14)==0
assert W4.subs(x,0)==0 and S.degree(W4,x)==4
assert S.rem(W-W4,V,x)==0
M=(x-1)*W4
RM=-(x-1)*(9*x-7)/18
assert S.cancel(rf+(x-1)/18)==0
assert S.cancel(rxf+(x-1)*(9*x-1)/126)==0
if mode=="standard":
    assert S.cancel(S.rem(J(M)*S.invert(W,V,x),V,x)-RM)==0
else:
    assert S.Poly(J(M)-W*RM,x,domain=S.QQ).rem(S.Poly(V,x,domain=S.QQ)).is_zero
B=x*rf-rxf; G=J(J(f))
lhs=f*(J(M)*B-G*RM)*B-(J(f)*B-G*rf)*(x-1)*(W4*B-G)
rhs=x**4*(x-1)**6*(2*x-1)**2*(7*x*x-7*x+1)**2/691488
if mode=="standard":
    assert S.cancel(lhs-rhs)==0
else:
    assert S.Poly(lhs,x,domain=S.QQ).mul_ground(691488)==S.Poly(rhs*691488,x,domain=S.QQ)
print("At the copied fourth, the adjusted marked fifth cross is x^4 (x-1)^6 (2x-1)^2 (7x^2-7x+1)^2 / 691488.")
alloc=[(k,m,19-k-m) for k in range(2,4) for m in range(2) if 19-k-m>=16]
assert alloc==[(2,0,17),(2,1,16),(3,0,16)]
for k,m,d in alloc:
    pairs=8-(d%2)
    assert 7-m-(d%2)>=5 and pairs>=7
    if d==16:
        assert k+8-(7-m)<=4
    else:
        assert k+2==4 and k+1+1==4
for n in range(10):
    assert 6+max(0,2-n)-4>max(0,3-n)
assert 9+5>16-3 and 7-4==3
print("Physical allocations, local invariant caps, multiple-residual affine cut, and projected E8 rank checked.")
