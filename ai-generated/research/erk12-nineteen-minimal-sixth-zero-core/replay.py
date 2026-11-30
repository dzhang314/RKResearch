"""Exact two-end determinant and positive square coefficients."""
import sympy as S
a = S.symbols("a")
M = S.Matrix([[a**(j+2)/(j+2) for j in range(3)],
              [S.Rational(1,j+3)-a/(j+2) for j in range(3)],
              [S.Rational(1,j+4)-a/(j+3) for j in range(3)]])
Q = 150*a**4-420*a**3+435*a**2-200*a+36
z = 10*a-7
assert S.expand(43200*M.det()-a**2*Q) == 0
assert S.expand(1800*Q-27*(z*z-5)**2-2*(9*z-13)**2-976) == 0
assert Q.subs(a,1) == 1
print("two-end determinant a²Q/43200; exact positive-square decomposition and retained a=1")
