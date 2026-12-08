#!/usr/bin/env python3
import sympy as s

def check(condition, name):
    if not condition:
        raise RuntimeError(name)

X,z,V,W,S,B,H,H2,a = s.symbols("X z V W S B H H2 a")
def same(lhs, rhs, name):
    check(s.cancel(lhs-rhs) == 0, name)

f=lambda x:x**2*(2-x)
w=lambda x:x**2*(x-1)*(3*x-7)/3
# First new compensated receiver: scalar moments on donor clocks 1,2.
D=(z**3-V)/3-(z**2-V)/2
u=(z**2-V)/2-D
same(12*(u+4*D-(z**4+(z-2)*V)/4),
     -3*(z-2)*(V-f(z)), "third compensated moment")
D0=s.factor(D.subs(V,f(z)))
u0=s.factor(u.subs(V,f(z)))
same(D0,z**2*(z-1)/6,"pooled tap")
same(u0,z**2*(z-1)/3,"single t tap")
same((1-z)*f(z)-u0,w(z),"fifth head")
# At the paired clock x=2, a54=(4+V)/12 and compensated L4 fixes W coefficient.
p_u=(4-2*V)/3
p_a=(4+V)/12
p_w=-4*p_a
same(p_u+16*p_a-2**5/s.Integer(5)-3*V/5,-p_w/5,
     "paired fourth primitive")
same(u0+8*D0,z**5/5+f(z)*(z**2+z-3)/5-w(z)/5,
     "new clock fourth primitive")
# The two stage-seven input kernels and their exact advances.
A1=X**2/2-V/2
A2=X**3/3-V/3
A3=X**4/4+(X-2)*V/4
A4=X**5/5+(X**2+X-3)*V/5-W/5
AV=(1-X)*V
ACV=W+AV
K1=A4-4*A3+4*A2+ACV-2*AV
G=s.Poly(X*(X-2)*(X-1)*(X-z),X)
K2=sum(G.nth(k)*[None,A1,A2,A3,A4][k] for k in range(1,5))
K=V*(3*X**2+3*X-14)+12*W+3*X**5-15*X**4+20*X**3
same(15*K1,K,"first kernel advance")
same(K1+4*K2,(X-z)*(X-2)*(V-f(X)),"two-kernel relation")
same(K.subs({V:f(X),W:w(X)}),0,"harmonic fifth head")
same(K.subs(X,2),4*(V+3*W+4),"old paired clock")
same(K.subs({X:2,W:-(V+4)/3}),0,"paired relation")
print("compensated first-seven identities: exact")
# Fixed Lobatto weight derivative identity.
D5=132*X**5-330*X**4+300*X**3-120*X**2+20*X-1
R=s.div(D5,X-a,X)[0]
I=s.integrate(X*(1-X)*R,(X,0,1))
same(I,(4620*a**4-9240*a**3+6111*a**2-1491*a+100)/210,
     "fixed primitive quotient")
same(s.rem(42*I*a*(1-a)*s.diff(D5,X).subs(X,a)-1,D5.subs(X,a),a),
     0,"Lobatto derivative weight")
print("fixed Lobatto derivative weight: exact")
# Quadratic ratio interpolation and the critical-clock residual.
Qinterp=((X-1)*(3*X-7)+(H-f(X))/H2)/(3*(2-X))
same(H*(3*X**2+3*X-14+12*Qinterp)+3*X**5-15*X**4+20*X**3,
     (H-f(X))*(-4*H+H2*(3*X**3-15*X**2+20*X))/(H2*(X-2)),
     "degree-five residual factorization")
print("quadratic interpolation factorization: exact")
# One complete split place covers every ordered fixed host pair.
pmod=479
roots=[i for i in range(pmod) if int(D5.subs(X,i))%pmod == 0]
check(roots==[64,163,240,317,416],"complete split")
check(132%pmod!=0 and all(int(s.diff(D5,X).subs(X,i))%pmod!=0 for i in roots),
      "simple full-degree fixed split")
guard_product=res_product=1
n=0
for p in roots:
    for q in roots:
        if p==q:continue
        n+=1
        t=p*pow(2,-1,pmod)%pmod
        PP=s.Poly(s.prod(t*X-r for r in roots if r not in (p,q)),X,modulus=pmod)
        H1v=int(PP.eval(1))%pmod
        H2v=int(PP.eval(2))%pmod
        L=s.Poly(-4*PP.as_expr()+H2v*(3*X**3-15*X**2+20*X),X,modulus=pmod)
        Q,rem=s.div(L,s.Poly(X-2,X,modulus=pmod))
        check(rem.is_zero and PP.degree()==3 and PP.diff().degree()==2 and Q.degree()==2,
              "division and exact residue degrees")
        guard=(t*H1v*H2v*int(PP.LC())*int(PP.diff().LC())*int(Q.nth(2)))%pmod
        res=int(s.resultant(PP.diff(),Q))%pmod
        check(guard!=0 and res!=0,"critical-clock gate")
        guard_product=guard_product*guard%pmod
        res_product=res_product*res%pmod
check((n,guard_product,res_product)==(20,266,291),"complete products")
print("split prime 479: 20 ordered host pairs, guard product 266, resultant product 291")
print("central three-special-peer lower-marker subchart excluded")
