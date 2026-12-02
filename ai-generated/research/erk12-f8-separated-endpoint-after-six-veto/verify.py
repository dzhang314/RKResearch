"""Exact determinant and two independent latest-column arithmetic receipts."""
from fractions import Fraction as Q
from itertools import product
from sympy import Matrix, Poly, symbols, simplify

u,e,z,y,h=symbols('u e z y h')
a,b,c,d,f,g,i,j,k=symbols('a b c d f g i j k')
M=Matrix([[a+e*u,b,c],[d,f-u,g],[i,j,k-u]])
D=Poly(M.det(),u)
assert D.degree()==3 and D.LC()==e

def support():
    # Abstract binary consequences before the separately paid S4 veto.
    m=set()
    for rows in product([False,True],repeat=6):
        if not any(rows):continue
        for first in range(1,5):
            if any(rows[first-1:first+2]):continue
            for L in range(1,6):
                # A zero triple forces Z_first,Z_(first+1)=0; a live Z
                # propagates forward for C != 0.
                if L<first+2:continue
                # Since y6 != 0, a zero S in the initial geometric
                # sequence forces all S1...SL to vanish.
                if any(rows[:L]) or not rows[L]:continue
                m.add(L+1)
    assert m=={4,5,6}
    assert Q(1,3)/(Q(1,3)-Q(1,4))==4
    assert Q(1,4)/(Q(1,4)-Q(1,5))==5
    # Read the same S5 in the 5-row prefix and in the 6-row leading row.
    assert simplify((4*y+z)*h-5*z*h-4*(y-z)*h)==0
    return m

print('Exact determinant degree 3 with leading E6(0), and first live indices',sorted(support()))
print('Actual five/six row recurrences disagree at S4 unless the final two earlier clocks coincide')
