"""Check the causal fifth-primitive and fourth-head elimination over Q exactly."""
import sympy as s

p,x,k,m,l=s.symbols('p x k m l')
F=s.Rational

def check(a,b):
    # No numerical eval, simplification assumptions, or equation solver.
    num,_=s.fraction(s.cancel(a-b))
    assert s.Poly(num).is_zero if num.free_symbols else num==0

# Fifth primitive with independently calibrated affine coefficients.
D=p*(k-1)**2+2*k*(p-1)**2
v=p*(k-1)*(k*p-1)/D
J=3*p*(k-1)+2*(p-k)*v
E=3*D+2*(p-k)*(k*p-1)
check(J,p*(k-1)*E/D)
G=F(1,2)+(k*(F(3,2)-p)-F(1,2))*(x-1)/(p-1)
W=-F(1,5)+(k*(p-1)-k*p**3/5+F(1,5))*(x-1)/(p-1)
S=l*(x-1)*(x-p)
B=k*(x-1)-S
M=B+k/p*S+G
res=B+k*p**2*S-F(2,5)*x**3*M-W
poly_b=5*p*(k*p*p-1)+2*(p-k)*x**3
poly_c=(1-k)*x*x+(1-k*p)*x+1-k*p*p
check(5*p*(p-1)*res/((x-1)*(x-p)),l*(p-1)*poly_b+p*poly_c)
poly_q=s.Poly(s.expand((k-1)*poly_b+(3*p*(k-1)+2*(p-k)*x)*poly_c),x)
assert poly_q.degree()==2
numerator=p*(k-1)*(k*p-1)
cleared=sum(c*numerator**m[0]*D**(2-m[0]) for m,c in poly_q.terms())
assert s.expand(cleared-2*k*p*(k-1)*(p-1)**2*D*(k*p*p-2*k*p+2*p-1))==0
print("Fifth primitive: exact nondegenerate factor k*p^2-2*k*p+2*p-1.")

# Restricted values on the surviving formal curve, not a numerical tableau.
k0=(1-2*p)/(p*(p-2))
a0=p*p-4*p+1
b0=5*p*p-14*p+5
v0=-p*(p+1)/a0
l0=a0/((p-1)*b0)
eta=-a0**3/(p*p*(p-2)*(p+1)*b0)
c=(1-2*p)/12
xi=(2-p)/3
check(D.subs(k,k0),-3*(p-1)**2*a0/(p*(p-2)**2))
check(v.subs(k,k0),v0)
check(J.subs(k,k0),-(p-1)*(p+1)*b0/((p-2)*a0))
check(l0*(p-1)*J.subs(k,k0),p*(k0-1))
check((2*M.subs({k:k0,l:l0})).subs(x,v0)/v0,eta)
check(xi*(F(1,2)-G.subs(k,k0).subs(x,p)),(1-k0*(p-2)**2)/4)
check(c,xi/2-F(1,4))
print("Earned third-clock, both denominator guards, and normalized primitive parameters: exact.")

# Genuine first fourth-clock test, including x=0: divide only by old factors.
G=G.subs(k,k0)
P=(x-1)*(x-p)*(x-v0)
V=m*P
S=l0*(x-1)*(x-p)-(v0-1)/(p-1)*V
B=k0*(x-1)-S-V
M=B+(k0/p)*S+eta*V+G
r1=s.cancel((B+k0*S+eta*v0*V-F(2,3)*x*M+F(2,3)*G)/P)
r2=s.cancel((B+k0*p*S+eta*v0**2*V-F(1,2)*x*x*M-c+xi*G)/P)
det=s.diff(r1,m)*r2.subs(m,0)-s.diff(r2,m)*r1.subs(m,0)
check(det,(p-1)**2*(2*p-1)*(p*p-p+1)*a0*(x-v0)/(2*p**3*(p-2)*b0**2))
print("Actual first fourth-clock determinant is a guarded nonzero multiple of x-v.")
