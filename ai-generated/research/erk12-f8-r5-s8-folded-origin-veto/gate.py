"""Original dense quartic second and third active clocks and dual-contact tests."""
import sympy as s
F=s.Rational
Y,r,a,b,l,t,z,m=s.symbols('Y r a b ell t z m')
I=lambda f,x:s.integrate(f,(Y,0,x))
def eq(v):
    assert s.factor(v)==0
# The old r-only zero nominal cubic works also when the ending tap g=0.
ea=-a*a/2
eb=s.S.Zero
w_b=(b*b/(2*a))*ea
eq(w_b+a*b*b/4)
P=Y*(Y-r)
# In the g=0 branch, old Le has only coordinate b nonzero; the
# difference from its D4 polynomial lies in the single a-coordinate e.
eq(I(P,r)+r**3/6)
print('g=0 old branch uses actual zero cubic L(e) with b-value -a*b^2/4')
E=lambda u:s.Matrix([[u**j for j in range(1,5)]])
J=lambda u:s.Matrix([[u**(j+1)/F(j+1)for j in range(1,5)]])
c=-l*l*(9*l*l-20*l+12)
V=lambda z:(1-z)/(1-l)*J(l)-c*(z-l)/(1-l)*J(s.S.One)
U=E(l)+c*E(s.S.One)
W=s.Matrix.vstack(U,(1-l)*V(t),J(t))
common=l**3*t*t*(t-l)*(l-1)**2*(t-1)
P0=s.cancel(8*W[:,[0,1,2]].det()/common)
P1=s.cancel(30*W[:,[0,1,3]].det()/common)
P3=s.cancel(5*W[:,[1,2,3]].det()/(common*l*t))
eq(s.gcd(s.resultant(P0,P1,t),s.resultant(P0,P3,t),l)-
   (l-1)*(3*l-2)*(9*l*l-20*l+12))
eq(P3.subs(l,F(2,3))-(11*t-10)/3)
l0,t0=F(2,3),F(10,11)
B=Y*(Y-l0)*(Y-1)
rat=I(B,t0)/I(B,l0)
assert rat==F(12825,14641)
O=U.subs(l,l0)
O2=E(t0)+c.subs(l,l0)*rat*E(s.S.One)
assert (J(t0)-rat*V(t0).subs(l,l0)-F(5400,161051)*O).applyfunc(s.factor)==s.zeros(1,4)
T=s.Matrix.vstack(O,O2,V(z).subs(l,l0),J(z))
eq(T.det()-128*z*z*(z-1)*(3*z-2)*(11*z-10)**2/32019867)
assert s.Matrix.vstack(O,O2,J(s.S.One))[:,:3].det()==F(1720,395307)
print('first two normalized 2/3,10/11; actual ratio and tap checked; third determinant has only collisions or match')
f=Y*(Y-l)
eq(I(f,t)*I(Y*f,l)-I(Y*f,t)*I(f,l)-l**3*t*t*(t-l)**2/24)
f=Y*(Y-1)*(Y-m)
p=s.cancel(12*I(f,l)/l**2)
q=s.cancel(60*I(Y*f,l)/l**3)
eq(q-4*p-((1+m)*l-4*m))
eq(p+4*(q-4*p)-(3*l*l-10*m))
g=Y*(Y-2*m/3)*(Y-m)
eq(12*I(g,Y)/Y**2-(3*Y*Y-20*m*Y/3+4*m*m))
eq(3*Y*Y-20*m*Y/3+4*m*m-3*(Y-10*m/9)**2-8*m*m/27)
print('dual-contact first-live annihilator forces m=3 ell^2/10 and (1+m)ell=4m; opposite quadrature signs')
