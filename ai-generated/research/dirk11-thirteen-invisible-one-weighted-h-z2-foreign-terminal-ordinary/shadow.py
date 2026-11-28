"""Independent exact proof of the ordinary-head terminal Cauchy factors."""
import sympy as S

X, q, u, d, x = S.symbols("X q u d x")
H = (X-d)*X*(X-u)*(X-x)
L = (X-d)*(X-x)
assert S.cancel(L/H-1/(X*(X-u))) == 0
Q = X*(X-u)
coeff = [1/S.diff(Q, X).subs(X, v) for v in [0, u]]
assert S.cancel(sum(c/(q-v) for v, c in zip([0,u],coeff))-1/(q*(q-u))) == 0

# The terminal-number pole cancels the factor q in the Jacobi cardinal,
# while the physical weighted-head x is not a foreign pole.
K, L0, ell, B, M, J = S.symbols("K L0 ell B M J")
Dsum = L0/(M*q*(q-u))
w = K/(M*q*J)
assert S.cancel(ell*Dsum/w-ell*L0*J/(K*(q-u))) == 0
print("ordinary x and dirty factors cancel; terminal reverse-zero pole cancels q against the Jacobi weight")
