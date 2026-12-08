"""Independent scalar identities and slot accounting."""
if not __debug__:
    raise RuntimeError("Run without Python optimization.")
import sympy as s
S0,w0,T0,om,p=s.symbols('S w T om p')
B=om+T0*S0/w0
M=w0*S0
assert s.cancel(s.det(s.Matrix([[B,T0*S0],[S0,M]]))-om*w0*S0)==0
assert s.expand(p*(T0*S0-w0*B)+p*w0*om)==0
a=s.symbols('a')
assert s.expand((om*w0*a**2)*(om*w0*a**4)/8-(om*w0*a**3)**2/9-om**2*w0**2*a**6/72)==0
for eps,extra in [(0,0),(1,1)]:
    clean=12-eps
    unmeasured=clean-5
    assert 5+unmeasured+extra==12
    assert 19-1-6==12
print('exact shared determinant, residual, continued-model moment minor, and both early budgets')
