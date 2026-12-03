
import sympy as s
from itertools import combinations
z,t,X=s.symbols("z t X")
D=lambda v:132*v**5-330*v**4+300*v**3-120*v*v+20*v-1
P=3*z*z-15*z+20
Q=-2*(3*z*z-9*z+4)*X*X+(9*z**3-21*z*z-8*z+20)*X-18*z**3+66*z*z-60*z
B=X**5/5-(z+3)*X**4/4+(3*z+2)*X**3/3-z*X**2
S=4*D(t*X)+15*D(2*t)*B
h=(X-2)*(X-z)*Q
pr=s.Poly(S,X).prem(s.Poly(h,X))

coeff=[]
for g in reversed(pr.all_coeffs()):
    c,factors=s.factor_list(g)
    assert len(factors)==1 and factors[0][1]==1
    n,= [f for f,k in factors]
    assert s.degree(n,t)==5
    coeff.append(n)
assert len(coeff)==4
R01=s.Poly(s.resultant(coeff[0],coeff[1],t),z)
R02=s.Poly(s.resultant(coeff[0],coeff[2],t),z)
assert R01.degree()==R02.degree()==65
lead_core=s.Poly(3*z*z-9*z+4,z)
assert R01.gcd(R02).monic()==(lead_core**10).monic()
assert s.expand(Q.subs(X,2)+4*(z-2))==0
assert s.expand(Q.subs(X,z)-z*(z-2)*P)==0
print("two exact degree-65 projections share only the prohibited quartic leader")
