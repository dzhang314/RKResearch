"""Exact elementary paired moment factors for the repeated-clock dense-five pruning."""
import sympy as S
a,b,c=S.symbols('a b c')
assert S.expand(S.Matrix([[a,b],[a*a,b*b]]).det()-a*b*(b-a))==0
assert S.expand(S.Matrix([[1,1,1],[a,b,c],[a*a,b*b,c*c]]).det()+(a-b)*(a-c)*(b-c))==0
print('Two-defect signed moment determinant and three-value profile Vandermonde checked exactly.')
