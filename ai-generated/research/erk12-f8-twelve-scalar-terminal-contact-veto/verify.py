"""Exact low-degree resultants for the true final-L adjoint and contact."""
from sympy import (
    Integer, Poly, QQ, Rational, cancel, degree, expand, factor,
    gcd, gcd_list, integrate, jacobi, resultant, symbols
)
a,u,T=symbols('a u T')
J=-1+20*T-120*T**2+300*T**3-330*T**4+132*T**5
assert expand(jacobi(5,1,1,2*T-1)/6)==J
assert J.subs(T,0)==-1 and J.subs(T,1)==1
assert all(integrate(T*(1-T)*J*T**j,(T,0,1))==0 for j in range(5))
G=(1-a)*J.subs(T,a)
D=[expand(-(1+G)/Integer((j+2)*(j+3))-a**(j+3)/Integer(j+3)+a**(j+2)/Integer(j+2))
   for j in range(4)]
assert all(D[j]==expand(integrate(T*(T-1)*T**j,(T,a,1))+
                  G*integrate(T*(T-1)*T**j,(T,0,1))) for j in range(4))
f=[Poly(d,a,domain=QQ).exquo(Poly(a*(a-1),a,domain=QQ)).as_expr() for d in D]
assert gcd_list(f)==1
print('normalized Jacobi5 / its exact five orthogonal moments; all four terminal functionals with live a(a−1) removed')
print('the full true size-six KP3 span is impossible here: divided terminal components have gcd 1')

def prim(z):
    return Poly(z,a,u,domain=QQ).clear_denoms()[1].primitive()[1].as_expr()
P=10*u**2-5*u+1
p0=P/(30*u**2)
theta=2/(1-u)
assert cancel(p0-(3*theta**2-15*theta+20)/(15*(theta-2)**2))==0
c0=1-p0
v=theta*c0
omega=v**3*(3*v**2-15*v+20)/16
s0=-p0*c0
s1=omega*u*(1-u)
lam=[cancel(s0*p0**j+s1*u**j) for j in range(2)]
S=[prim(30*u*u*f[j+2]-(30*u**3+P)*f[j+1]+u*P*f[j]) for j in (0,1)]
for j in (0,1):
    assert cancel(S[j]/(30*u*u*(f[j+2]-(p0+u)*f[j+1]+p0*u*f[j]))) in QQ
rawAmp=cancel(f[1]*lam[0]-f[0]*lam[1])
Amp,Damp=rawAmp.as_numer_denom()
Dpol=Poly(Damp,u,domain=QQ)
d0=0;d1=0
while Dpol.eval(0)==0:
    Dpol=Dpol.exquo(Poly(u,u,domain=QQ));d0+=1
while Dpol.eval(1)==0:
    Dpol=Dpol.exquo(Poly(u-1,u,domain=QQ));d1+=1
assert Dpol.degree()==0 and not Dpol.is_zero and (d0,d1)==(9,4)
Amp=prim(Amp)
assert [(degree(s,a),degree(s,u)) for s in S]==[(4,3),(4,3)]
assert (degree(Amp,a),degree(Amp,u))==(4,13)
print('true two-contact equations bidegrees (4,3),(4,3),(4,13); only live u^9(u−1)^4 amplitude denominator')

R0=Poly(resultant(S[0],S[1],u),a,domain=QQ)
R1=Poly(resultant(S[0],Amp,u),a,domain=QQ)
R2=Poly(resultant(S[1],Amp,u),a,domain=QQ)
assert (R0.degree(),R1.degree(),R2.degree())==(24,64,64)
F,Gd,H=R0.gcdex(R1)
assert H==Poly(1,a,domain=QQ) and F*R0+Gd*R1==H
assert gcd(R0,R2)==H
print('exact resultant degrees 24/64/64; Bézout identity gives 1 in a; independent second amplitude gcd also 1')
