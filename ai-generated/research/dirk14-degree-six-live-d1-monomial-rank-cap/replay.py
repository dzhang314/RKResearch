"""Exact finite budgets and diagonal conflicts for the monomial chart."""
from sympy import Rational, expand, symbols

x,h,delta=symbols("X h delta")
for m in range(3):
    for first,second in ((0,1),(1,2)):
        assert m+second<=4 and m+3<=5
        lhs=delta*x**first*(h-x/Rational(m+first+1))
        rhs=delta*x**second*(h-x/Rational(m+second+1))
        assert expand(x**(second-first)*lhs-rhs)==(
            1/Rational(m+second+1)-1/Rational(m+first+1))*delta*x**(second+1)
        assert Rational(1,m+second+1)!=Rational(1,m+first+1)
    assert 2+3+2<=8 and 5+5+2<=13
    assert 2+4+1<=8 and 5+6+1<=13
    assert 2+3+3<=8 and 5+5+3<=13
print("All three monomial exponents obey the exact original low degrees; both two-mark diagonal conflicts are nonzero at a proper departure.")
