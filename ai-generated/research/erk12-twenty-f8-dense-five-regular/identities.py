"""Exact polynomial identities in the dense head regular scalar reduction."""
import sympy as S
Q=S.Rational
x,l,t=S.symbols("x l t")
p=x*(x-1)
G=x**5-5*x**4/2+25*x**3/11-10*x*x/11+5*x/33-Q(1,132)
G4=x**4-2*x**3+4*x*x/3-x/3+Q(1,42)
g=G.subs(x,1)
I=lambda f,s:S.integrate(f,(x,0,s))
assert g==Q(1,132) and S.expand(G.subs(x,1-x))==-G
assert all(I(-p*G*x**j,1)==0 for j in range(5))
assert all(I(-p*G4*x**j,1)==0 for j in range(4))
assert S.gcd(G4,G)==1
assert I(G*G,1)==2*g*I(x*G,1) and I(x*G*G,1)==g*I(x*G,1)
I0=lambda s:[I(p*x**j,s)for j in range(3)]
E0=lambda s:[(p*x**j).subs(x,s)for j in range(3)]
M=S.Matrix([I0(1),I0(l),E0(l)])
assert S.factor(M.det())==-l**4*(l-1)**4/120
A=-t**2*(t-l)**2*(2*l*t-3*l-4*t+5)/(l-1)**3
B=-t**2*(t-1)**2*(-5*l*l+4*l*t+3*l-2*t)/(l**3*(l-1)**3)
C=t**2*(t-l)*(t-1)**2/(l**2*(l-1)**2)
assert all(S.cancel(f)==0 for f in list(S.Matrix([[A,B,C]])*M-S.Matrix([I0(t)])))
z,p,s,A0,B0,i0,g0,tau=S.symbols('z p s A B I g tau')
pr_s=-g0*(A0+B0*s)
pr_p=-g0*(A0+B0*p)
assert S.expand((1+tau*p)*pr_s/g0-(1+tau*s)*pr_p/g0+(p-s)*i0/g0
             -(p-s)*(B0+i0/g0-tau*A0))==0
print("exact Jacobi endpoint masses, chronological second primitive coordinates and paired late equation")
