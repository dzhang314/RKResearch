"""Exact certificate for the row-11 bridge and shared prefix cut (SymPy)."""
from sympy import (symbols, integrate, diff, prod, Matrix, Rational, expand,
                   cancel, resultant, degree, Poly, gcd)

# Pair selector.
y, u, v, a = symbols('y u v a')
Q = y**2*(y-1)**2
P = expand(30*((u-y)*Q+integrate(Q,(y,0,y))))
D5 = lambda x: 132*x**5-330*x**4+300*x**3-120*x**2+20*x-1
D = expand(D5(1-a*y))
X = (1,u,v)
d = 6*u**2-15*u+10
assert P.subs(y,1)==1 and not expand(P.subs(y,u)-u**3*d)
B = (18*u**3*v-18*u**3-12*u**2*v**2-21*u**2*v+33*u**2+
     18*u*v**2-4*u*v-15*u-4*v**2+5*v)
m = Matrix([[f.subs(y,x) for f in (P,y*P,integrate(P,(y,0,y)))] for x in X])
assert not expand(m.det()+10*u**3*v**2*(u-1)*(u-v)*(v-1)*B)
f = lambda x: cancel((D.subs(y,x)-P.subs(y,x)*D.subs(y,1))/(x-1))
F,G = f(u), f(v)
T = resultant(G,B,v)
U = resultant(F,T,a)
U68 = Poly(cancel(U/(u**15*(u-1)**7*d**5)),u)
U68 = U68.clear_denoms()[1].primitive()[1]
assert U68.degree() == 68
allowed = set(range(69))
for prime, expected in [(19,[1,2,6,10,49]), (31,[13,55]), (37,[1,3,19,22,23])]:
    mod_poly = Poly(U68.as_expr(),u,modulus=prime)
    assert mod_poly.degree() == 68
    factors = mod_poly.factor_list()[1]
    assert all(multiplicity == 1 for factor,multiplicity in factors)
    degrees = sorted(factor.degree() for factor,_ in factors)
    assert degrees == expected
    sums = {0}
    for d0 in degrees:
        sums |= {i+d0 for i in sums}
    allowed &= sums
assert allowed == {0,68}

# At a place over u=26 mod 29 we need leading units for F and B, not T.
p = 29
m29 = lambda f,x: Poly(f,x,modulus=p)
assert U68.eval(26)%p == 0 and U68.diff().eval(26)%p != 0
F0,T0 = [m29(poly.subs(u,26),a) for poly in (F,T)]
assert F0.degree()==degree(F,a) and gcd(F0,T0)==m29(a-21,a)
G0,B0 = [m29(poly.subs({u:26,a:21}),v) for poly in (G,B)]
assert B0.degree()==degree(B,v) and gcd(G0,B0)==m29(v-5,v)
print('selector degree 68, irreducible; place u=26, a=21, v=5 mod 29')

# Scalar models from five moments, solving the terminal mass by K(y D)=0.
def mod(x):
    num,den=cancel(x).as_numer_denom()
    return int(num)*pow(int(den),-1,p)%p
X0=(1,26,5)
P0=P.subs(u,26)
mass={x: mod(1/(P0.subs(y,x)*prod(x-w for w in X0 if w!=x))) for x in X0}
K0=lambda f: -sum((x-5)*mass[x]*f.diff(y).subs(y,x) for x in X0)
z=K0(y*D.subs(a,21))%p
assert list(mass.values())==[9,20,10] and z==24
L=[]
for i in range(5):
    f=21*y*(1-21*y)**i
    L.append([sum(mass[x]*f.subs(y,x) for x in X0), K0(f)-z*f.diff(y).subs(y,0)])
assert all(not integrate(y**(i+1)*(1-y)*D5(y),(y,0,1)) for i in range(5))
M=Matrix([[Rational(1,(i+j+2)*(i+j+3)) for j in range(5)]for i in range(5)])
assert mod(M.det())!=0
GK=(M.inv()*Matrix(L)).applyfunc(mod)
assert GK==Matrix([[2,23],[16,23],[24,17],[4,21],[7,0]])
print('scalar model coefficients, increasing powers 1 to 5:',GK.tolist())
x,t = symbols('x t')
g,k=[sum(GK[i,j]*x**(i+1) for i in range(5)) for j in range(2)]
J=k.diff(x).subs(x,0)*g-g.diff(x).subs(x,0)*k
poly=lambda f:m29(f,x)
J0=poly(cancel(J/x**2))
J1=poly(cancel(J.diff(x)/x))
assert J0.degree()==J1.degree()==3 and J0.nth(0)!=0
assert gcd(J0,J0.diff()).degree()==0
assert gcd(J1,poly(J1.as_expr().subs(x,2*x))).degree()==0
assert gcd(poly(g),poly(D5(x))).degree()==0
cross=lambda f:cancel((f.subs(x,t)*D5(x)-f*D5(t))/(t-x))
R=poly(resultant(cross(g),cross(k),t)).exquo(poly(D5(x)**4))
assert R.degree()==12 and gcd(R,R.diff()).degree()==0
print('jet tests and degree-12 simple-fibre test passed')

# Two possible chronological types at rows 6/7.
prim=lambda f:integrate(f,(x,0,x))
H=x**2*(x-2)**2
T=prim(H)
L=prim(T)
assert not cancel((L-T*L.subs(x,2)/T.subs(x,2))/(x-2)-T+x**3*(x-2)**2/6)
S=symbols('S')
H=x*(x-1)*(x-2)*(x-S)
T=prim(H)
dS=3*S**2-15*S+20
assert T.subs(x,2)==Rational(-4,15) and not expand(T.subs(x,S)+S**3*dS/60)
def residual(L):
    f=L/T
    line=((x-S)*f.subs(x,2)-(x-2)*f.subs(x,S))/(2-S)
    return cancel((L-line*T)/(x**2*(x-2)*(x-S)))
r,s=map(residual,(prim(T),prim(x*(x-2)*(x-S))))
assert degree(r,x)==degree(s,x)==2
assert not cancel(resultant(r,s,x)+S*(S-2)**2/(144*dS))
print('both grade-six rank calculations passed')
