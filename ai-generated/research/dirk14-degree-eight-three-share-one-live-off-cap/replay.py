import sympy as S
T,y,z=S.symbols("T y z")
p=T*(T-y)*(T-z)
J=lambda p:S.Poly(p,T).integrate().as_expr()
assert S.expand(J(p).subs(T,z)*J(T*p).subs(T,y)
                -J(T*p).subs(T,z)*J(p).subs(T,y)
                +y**3*z**3*(y-z)**3/120)==0
print("The two original off primitive comparisons have exact nonzero determinant at separated proper clocks.")
