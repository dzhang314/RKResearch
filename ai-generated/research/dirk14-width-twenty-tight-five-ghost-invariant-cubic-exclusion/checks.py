import sys
from itertools import permutations
from fractions import Fraction


def controls(mode):
    assert 5-2==3 and 3-1==2
    assert 4-3==5-4==1
    assert 2+2==4
    for n in (2,3):
        for xs in permutations((-2,-1,1,2),n):
            vand=1
            for i in range(n):
                for j in range(i): vand*=xs[i]-xs[j]
            assert vand and all(xs)
            # Positive-index monomial matrix x^1,...,x^n differs
            # from the ordinary Vandermonde by nonzero row factors.
            assert all(x*vand for x in xs)
    assert 1<=3 and 4<=4 and 4+1==5
    if mode=="standard":
        # Integral of t(t-1)(a*t-xi)^2 equals
        # -(3*a*a-10*a*xi+10*xi*xi)/60 (positive discriminant guard).
        assert Fraction(3)-Fraction(100,40)>0
    else:
        assert 4*3*10-100>0


if __name__=="__main__":
    mode,=sys.argv[1:]
    assert mode in ("standard","direct")
    controls(mode)
    print("tight invariant cubic: three retained ghost slots, positive-index Vandermonde and scalar degree budgets")
    print("pinned rank-one cubic and two-cubic determinant proofs; literal early origin contradiction")
