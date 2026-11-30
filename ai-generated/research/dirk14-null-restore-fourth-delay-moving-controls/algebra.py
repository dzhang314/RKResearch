"""Small exact symbolic receipts for the alternate controls and high quotient."""
from sympy import Matrix, Poly, Rational as Q, cancel, interpolate, symbols

x,k=symbols("x k")
u=-k*(1+k)/(1-4*k+k*k)
h2=-k**3*(2-k)/(1-2*k)
h3=-k**3*(1+k)**2*(2-k)*(5-14*k+5*k*k)/(1-4*k+k*k)**4
p0=interpolate([(0,0),(1,1),(k,h2),(u,h3)],x)
M=x*(x-1)*(x-k)*(x-u)
for p in [p0,M]:
    pj=Poly(p,x).integrate().as_expr()
    V=interpolate([(1,pj.subs(x,1)),(k,pj.subs(x,k)/h2)],x)
    assert cancel(pj.subs(x,u)-h3*V.subs(x,u))==0
print("scaled three-singleton ratios and both independent fourth-amplitude primitive terms")

d,z,n,l,aa,b,q0,q1,q2,q3=symbols("d z n l A B q0 q1 q2 q3")
kk=-l*z/n
p=d**3+aa*d*d+b*d+kk
q=q0+q1*d+q2*d*d+q3*d**3
N=(n*q0+l*d*q3)*p-l*(d-z)*q
Z=(n*b*q0+l*kk*q3-l*q0+l*z*q1
   +(n*aa*q0+l*b*q3-l*q1+l*z*q2)*d
   +(n*q0+l*(aa+z)*q3-l*q2)*d**2)
assert cancel(N-d*Z)==0 and Poly(Z,d).degree()==2
print("true scalar pairing yields at most two zero-self ninth clock candidates")

W=x*(x-1)*(x-Q(2,3))*(x-Q(1,3))
integ=lambda A:Poly(A,x).integrate().eval(1)
m=[integ(W*x**r) for r in range(10)]
H=Matrix([[m[i+k]for k in range(3)]for i in range(3)])
assert H.det()==Q(1,21604060800)
for k in range(3,8):
    b=H.inv()*Matrix(m[k:k+3])
    psi=x**k-sum(b[j]*x**j for j in range(3))
    assert all(integ(W*x**j*psi)==0 for j in range(3))
    assert Poly(psi,x).degree()==k and Poly(psi,x).LC()==1
print("exact monic signed moment tests admit a cubic scale selector and quadratic remainders")
