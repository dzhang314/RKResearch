"""Symbolic local identities for the last one-label dense-five old branches."""
import sympy as S
a,x,y,z,h,V,H,J,X,T=symbols=S.symbols('a x y z h V H J X T')
R=S.Rational
zero=lambda t:S.cancel(t)==0

# Independent square: actual columns at a,a,y and the first honest raw-5 residual.
mat=S.Matrix([[a,a,y],[a*a,a*a,y*y],[0,h,y*y]])
assert zero(mat.det()-a*h*y*(a-y))
m=S.solve([H+y*J-z*z/2,2*y*H/3+y*y*J-z**3/3],[H,J])
assert zero((4*y**3*J-z**4+2*y*y*H).subs(m)+z*z*(z-y)**2)
b=S.interpolate([(0,0),(-a*a,-a**3),(h-a*a,a**3/2+3*a*(h-a*a)/2)],T)
f=b-a**3/2-3*a*T/2
assert S.degree(f,T)==2 and zero(f.subs(T,-a*a)) and zero(f.subs(T,h-a*a))
c=2*y/3
q1=2*c*c*y*y-y**4
q2=4*((c+y)*z**3/3-c*y*z*z/2)-z**4
U=y*y-y+R(1,5)
assert zero(S.rem(((y-1)*q1+(z-1)*q2).subs(z,1-y),U,y)-R(2,75))
assert R(5,12)*R(2,75)==R(1,90)

# Aligned chain/bush case with at least three modular clock blocks.
v4=y*y*(2*y-3*x)
F4=(4*x*(y-x)-y*y)/(2*y-3*x)
F=lambda t:x+(F4-x)*(t-x)/(y-x)
eq0=[H*x+J*y-z*z/2-V/(2*x), H*x*x+J*y*y-(z**3+V)/3]
m=S.solve(eq0,[H,J])
A=(-H*x**3+J*v4+x*(z-x)*V/(2*y-3*x)).subs(m)
B=(4*(H*x**3+J*y**3)-z**4-F(z)*V).subs(m)
assert zero(S.diff(A,V)*B-S.diff(B,V)*A-x*z*z*(x-z)*(y-z)**2/(2*y-3*x))
p=S.factor(3*(2*y-3*x)*S.diff(A,V));q=S.factor(3*(2*y-3*x)*S.diff(B,V))
assert zero(p-(x*y+3*x*z-2*y*y))
assert zero(q-(5*x*y-3*x*z-4*y*y+3*y*z))
assert zero(p.subs(z,x)+(2*y-3*x)*(y+x))
assert zero(q.subs(z,x)+(2*y-x)*(2*y-3*x))
assert zero(p.subs(z,y)-2*y*(2*x-y)) and zero(q.subs(z,y)-y*(2*x-y))

Hs=S.solve(-x*H/2+y*(1-3*y/(2*x))*J,H)[0]
AA=(-x**3*H+v4*J+3*x*(a-x)/(2*y-3*x)*(x*x*H+y*y*J)).subs(H,Hs)/J
BB=(4*(x**3*H+y**3*J)-3*F(a)*(x*x*H+y*y*J)).subs(H,Hs)/J
assert zero(AA-2*y*(x-y)*(3*a*x+x*y-2*y*y)/(2*y-3*x))
assert zero(BB-2*y*(x-y)*(-3*a*x+3*a*y+5*x*y-4*y*y)/(2*y-3*x))
assert zero((3*a*x+x*y-2*y*y).subs(a,2*(y-x))+(2*x-y)*(3*x-2*y))
c3=4*((x+2*x)*(z**3+V)/3-2*x*x*(z*z/2+V/(2*x)))-z**4
assert zero(c3+z*z*(z-2*x)**2)
assert zero(S.integrate(X*X*(X-y)**2*(X-1),(X,0,1))+(5*y*y-6*y+2)/60)

# Aligned chain/bush case with a single modular clock block.
u=S.solve([H*x+J*(3*x/2)-z*z/2,H*x*x+J*(3*x/2)**2-z**3/3],[H,J])
assert zero((4*J*(3*x/2)**3-z**4+2*x*(3*x/2)**2*H).subs(u)+z*z*(z-3*x/2)**2)
P=R(10,3)*x*X**3-3*x*x*X*X-X**4
assert zero(S.integrate((X-1)*P,(X,0,1))-(15*(x-R(1,3))**2+R(1,3))/60)
print('Exact one-label identities: early copies, mixed cubic defect, Lobatto failure 1/90, and both positive terminal tests.')
