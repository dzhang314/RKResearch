"""Exact replay of the causal degree-five hull value ranks."""
from itertools import permutations
import sys
import sympy as s

mode = sys.argv[1]
assert mode in ("fast", "direct")
x, a, b, c = s.symbols("x a b c")
V = (x-a)*(x-b)*(x-c)

if mode == "fast":
    # Symbolic integration and determinant over the rational polynomial ring.
    H = [s.Poly(x**j*V,x).integrate().as_expr() for j in range(3)]
    M = s.Matrix([[h.subs(x,z) for h in H] for z in (a,b,c)])
    D, D0 = M.det(), M.subs(a,0).extract([1,2],[0,1]).det()
else:
    # Integrate the monic-hull coefficient list directly. Compute the
    # determinant by its alternating sum, independent of the matrix backend.
    coeff = [1]
    for u in (a,b,c):
        coeff = [-u*coeff[0]] + [
            coeff[i-1]-u*coeff[i] for i in range(1,len(coeff))
        ] + [coeff[-1]]
    def J(z,j):
        return sum(q*z**(i+j+1)/s.Integer(i+j+1) for i,q in enumerate(coeff))
    def det(m):
        n = len(m)
        return sum((-1)**sum(v[i]>v[j] for i in range(n) for j in range(i+1,n))
                   *s.prod(m[i][v[i]] for i in range(n))
                   for v in permutations(range(n)))
    M = [[J(z,j) for j in range(3)] for z in (a,b,c)]
    D = det(M)
    D0 = det([[M[i][j].subs(a,0) for j in range(2)] for i in (1,2)])

assert s.Poly(720*D+a*a*b*b*c*c*(a-b)**3*(a-c)**3*(b-c)**3,a,b,c).is_zero
assert s.Poly(120*D0-b**3*c**3*(b-c)**3,b,c).is_zero
print("Exact primitive matrix has rank three off zero and rank at least two with a live origin.")
