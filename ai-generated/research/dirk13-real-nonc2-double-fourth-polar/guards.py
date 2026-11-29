import sympy as s
k,t,X,z,h=s.symbols('k t X z h')
A=15*k*k+30*k+5;B=20*k**3+15*k*k-30*k-5;C=6*k**4-4*k**3-9*k*k+6*k+1;poly=A*t*t+B*t+C
disc=s.discriminant(poly,t);p=8*k**4+40*k**3+57*k*k+14*k+1
assert s.factor(disc-5*(k-1)**2*p)==0 and s.gcd(p,s.diff(p,k))==1
assert s.gcd(s.gcd(A,B),C)==1
G=s.groebner([A,poly],t,k,domain=s.QQ)
assert G.reduce(5*t+6*k-1)[1]==0
B0=5*t*k+5*t+3*k*k-k-2
assert G.reduce(B0)[1]==0
F=X*(X*X-h*X+h*h/5)
assert s.factor(30*s.integrate((X-z)*(X-h)*F,(X,0,z))+z**3*(z-h)**3)==0
print('The head-first curve is primitive, irreducible over Q(k); the lower-degree leading fiber forces B=0, prohibited.')
print('Exact return read: 30J_z[(Y−z)(Y−h)Y(Y²−hY+h²/5)]=−z³(z−h)³.')
