"""Endpoint-only single-mismatch obstruction: exact eliminant and fixed-field degree test."""
import sympy as S
x,y=S.symbols('x y')
B=x**2*(x-2)**2/4;K=-x**2*(6*x*x-23*x+21)/12
I=lambda poly:S.integrate(poly,(x,0,y))
w=S.cancel(I(x*B)/I(B));D=lambda z:-(z-2)*(z+7)/4
res=S.factor((w-2)*I(K)-D(w)*I(B))
expected=y**4*(y*y-6*y+10)*(5*y**3-36*y*y+90*y-80)/(192*(3*y*y-15*y+20))
assert not S.cancel(res-expected)
assert all((5*i**3-36*i*i+90*i-80)%11 for i in range(11))
assert 3*20*4-15**2>0 and 4*10-6**2>0
print('Single changed clean abscissa: the original three integrals force the normalized endpoint to solve 5y^3-36y^2+90y-80=0.')
print('Its degree is preserved modulo 11, where it has no root. The two remaining quadratic factors are positive on the reals.')
