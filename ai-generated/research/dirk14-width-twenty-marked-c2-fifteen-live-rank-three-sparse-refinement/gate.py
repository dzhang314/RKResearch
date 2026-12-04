"""Rank-three sparse-feed moment and early physical rank checks."""
import sys
import sympy as S

mode=sys.argv[1]
x,s,t,b=S.symbols("x s t b")
QQ=S.QQ
J=lambda f:S.integrate(f,(x,0,x))
D=QQ.frac_field(s,t)
P=lambda f:S.Poly(f,x,domain=D)
Q=P(x*x-s*x+t)
p=x*Q.as_expr()
I,I1,H=J(p),J(x*p),J(J(p))
den=2*s*s-9*t
psi=(6*(s*s-4*t)*x-s*t)/(5*den)
if mode=="fast":
    assert (P(I1)*P(I).invert(Q))%Q==P(psi)
else:
    assert (P(I1)-P(psi)*P(I))%Q==P(0)
assert P(Q.resultant(P(I)))==P(-t**3*den/144)
assert P(I1)-P(psi)*P(I)==Q*P(x*x*((s*s-6*t)*x+s*t)/(10*den))
r=-s*t/(s*s-6*t)
assert S.cancel(I.subs(x,r)-s*s*t**3*den*(5*s*s-24*t)/(12*(s*s-6*t)**4))==0
S0=(1-3*t)*x**4+(-16*t+48*t*t)*x**3+(10*t-12*t*t)*x*x-20*t*t*x+20*t**3
a0=S.cancel(((x-r)*p*H-I*(I1-r*I)).subs(s,1))
assert P(a0)==P(-x**4*S0/(240*(1-6*t)))
disc= -1280*t**7*(3*t-1)*(5*t-1)*(9*t-2)*(24*t-5)**4
assert S.expand(S.discriminant(S0,x)-disc)==0
for ts in (S.Rational(1,10),S.Rational(6,25)):
    f=S.Poly(S0.subs(t,ts),x)
    if mode=="fast":
        assert f.count_roots(-S.oo,S.oo)==0
    else:
        chain=f.sturm()
        for neg in (False,True):
            signs=[S.sign(g.LC())*(-1 if neg and g.degree()%2 else 1) for g in chain]
            assert sum(y!=z for y,z in zip(signs,signs[1:]))==2
print("Exact all-early three-pool fourth-clock formula, quartic, discriminant, and interval pruning.")

D=QQ.frac_field(b)
P=lambda f:S.Poly(f,x,domain=D)
Q=P(x*x-S.Rational(6,5)*x+S.Rational(3,10))
p=x*Q.as_expr()
I=J(p)
r=S.Rational(7,8)
donor=P((x-r)*I)
if mode=="fast":
    z0=P(x)
    zb=P(x*(x-1)*(x-b))
    F0=z0*((donor*z0.invert(Q))%Q)
    Fb=zb*((donor*zb.invert(Q))%Q)
    W0=J(F0.as_expr()).subs(x,1)
    Wb=J(Fb.as_expr()).subs(x,b)
else:
    u,v=[(6+e*S.sqrt(6))/10 for e in (-1,1)]
    F=S.QQ.algebraic_field(S.sqrt(6)).frac_field(b)
    def lagrange(nodes,y):
        v0=S.prod(x-z for z in nodes if z!=y)
        return v0/v0.subs(x,y)
    def calc(nodes,end):
        return sum(F.convert((y-r)*I.subs(x,y)*J(S.expand(lagrange(nodes,y))).subs(x,end)) for y in (u,v))
    W0=F.to_sympy(calc([0,u,v],1))
    Wb=F.to_sympy(calc([0,u,v,1,b],b))
rho0=-J((x-1)**2*p).subs(x,1)
rhob=-J((x-1)*(x-b)*p).subs(x,b)
assert W0==-S.Rational(1,800) and rho0==-S.Rational(1,600)
assert D.convert(rho0*Wb-rhob*W0)==D.convert(b**3*(b-1)**3*(b-S.Rational(3,4))**2/
                                                        (24000*Q.eval(b)))
print("Both original first-two dirty rank generators checked; the interposed two-pool second clock cannot be 3a/4.")
