"""Exact local chronological identities for the remaining low-rank old branches."""
import sympy as S
a,x,y,z,h,v=S.symbols('a x y z h v')
q=S.Rational
p=S.det(S.Matrix([[a,x,y],[a*a,x*x,y*y],[0,h,y*y]]))
relation=3*a*h-2*y*(a*x+h-x*x)
assert S.expand(p+a*a*y*h/2-a*y*relation/2)==0
H,J=S.symbols('H J')
u=S.solve([H+y*J-z*z/2,2*y*H/3+y*y*J-z**3/3],[H,J])
assert S.expand((4*y**3*J-z**4+2*y*y*H).subs(u)+z*z*(z-y)**2)==0
raw4=S.solve([a*H+x*J-x*x/2,H+v/(2*a*x),3*x*x*J-x**3-v],[H,J,v])
assert raw4[J]==0 and S.factor(raw4[H]-x*x/(2*a))==0 and raw4[v]==-x**3
print('Exact early column determinant, local fourth-state square and same-clock duplicate.')
