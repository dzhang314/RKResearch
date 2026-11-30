"""Exact local algebra for the dense-five obstruction in a real seven-row B6 bank."""
import sympy as S
X,u,a,x,y,z,V,H,J=S.symbols('X u a x y z V H J')
q=S.Rational

# The unique nominal primitive with zero endpoints/derivatives and old leaf-read integral.
p=X**2*(X-a)**2
assert S.expand(S.integrate((X-a/2)*p,(X,0,a)))==0
assert S.integrate(p,(X,0,a))==a**5/30

# Size-two support one, at least three size-three chain residual coordinates.
v4=y**2*(2*y-3*x)
sol=S.solve([H*x+J*y-z**2/2-V/(2*x),
             H*x**2+J*y**2-(z**3+V)/3],[H,J])
A=S.factor((-H*x**3+J*v4+x*(z-x)*V/(2*y-3*x)).subs(sol))
r4=(4*x*(y-x)-y*y)/(2*y-3*x)
B=S.factor((4*(H*x**3+J*y**3)-z**4-(x+(r4-x)*(z-x)/(y-x))*V).subs(sol))
C=S.diff(A,V)*B-S.diff(B,V)*A
assert S.factor(C-x*z**2*(x-z)*(y-z)**2/(2*y-3*x))==0

# Size-two support one, chain and bush size-three defects only at row 3.
ys=3*x/2
S1=S.solve([H*x+J*ys-z**2/2,H*x*x+J*ys*ys-z**3/3],[H,J])
assert S.factor((4*J*ys**3-z**4+2*x*ys**2*H).subs(S1))==-z**2*(3*x-2*z)**2/4

# Size-two support two, all other rows already truthful through three.
S2=S.solve([H+J*y-z**2/2,2*y*H/3+J*y*y-z**3/3],[H,J])
assert S.factor((4*J*y**3-z**4+2*y*y*H).subs(S2))==-z**2*(y-z)**2

# Size-two support five, specialized positive Christoffel kernel.
M=S.Matrix(3,3,lambda i,j:q(1,i+j+2))
K=(S.Matrix([[1,X,X**2]])*M.inv()*S.Matrix([1,u,u**2]))[0]
for j in range(3):
    assert S.expand(S.integrate(X**(j+1)*K,(X,0,1))-u**j)==0
F=S.integrate(X*K,(X,0,u))
S0=150*(u*u-q(7,5)*u+q(9,20))**2+6*(u-q(11,12))**2+q(7,12)
assert S.expand(F-u*u*S0)==0
print('Exact midpoint primitive, support-one/ two chronological obstructions, and positive support-five kernel.')
