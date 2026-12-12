#!/usr/bin/env python3
# Symbolic cross-checks only; the original tableau and rank arguments are in README.md.
from sympy import symbols, expand

v, w, g, r, p, eta, s, P, rho = symbols('v w g r p eta s P rho')
U = v*v-v*g
square = v*v-v*r-eta*p*w
assert expand(eta*p*v*w-U*(g-r)-v*g*(g-r)-v*U+v*square) == 0

# The affine identity uses G=pS and G-R=pP+rho, performed before any division.
za = eta*w-v*P
Y = v*za-rho*v*s
Ua = U.subs(g,p*s)
sa = square.subs(r,p*s-p*P-rho)
assert expand(p*Y-(v+rho)*Ua+v*sa) == 0

# Pointwise cubic residue after using both the square and the true adjoint product.
h, b = symbols('h b')
assert expand(eta**2*p*b*w*w-h*v*(v-r)**2+eta*b*w*square
              +v*(v-r)*(h*(v-r)-eta*b*w)) == 0
print('Silent-origin supported-product and cubic-residue identities: exact.')
