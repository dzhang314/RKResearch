"""Two exact primitive determinants for moving double-proper old repeats."""
import sympy as S

x,l,r,s=S.symbols("x l r s")
J=lambda p,z:S.integrate(S.expand(p),(x,0,z))
M=x*(x-l)*(x-r)*(x-s)
nor=x*(x-l)*(x-s)
det=J(M,l)*J(nor,s)-J(M,s)*J(nor,l)
assert S.expand(det-l**3*s**3*(s-l)**3/120)==0
z=S.sqrt(5)
assert S.simplify((J(M,l)+J(M,r)).subs({l:(5-z)/10,r:(5+z)/10})-(s-1)/300)==0
B=x*(x-1)
assert S.expand(S.diff(B**2,x)*(x*B**2)-S.diff(x*B**2,x)*B**2+B**4)==0
print("Exact two-proper determinant l³s³(s−l)³/120, and the dirty singleton Lobatto gate s=1.")
print("The two B² primitive modes have one-point compatibility determinant −B⁴.")
