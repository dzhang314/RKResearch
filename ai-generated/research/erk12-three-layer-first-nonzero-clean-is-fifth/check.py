"""Exact polynomial identities for four putative dirty predecessors."""
from sympy import Poly, symbols, rem, expand, integrate, resultant, factor

X, u, v, l, k = symbols('X u v l k')
D = X**2 + u*X + v
H = X**2 + l*X + k


def J(f):
    return integrate(f, X)


def E(H):
    return J(v*H - H.subs(X, 0)*D)


def bracket(f, g):
    a = Poly(rem(expand(f), D, X), X)
    b = Poly(rem(expand(g), D, X), X)
    return factor(a.nth(1)*b.nth(0) - b.nth(1)*a.nth(0))


def eq(f, g):
    assert factor(f-g) == 0


A = J(X*D)
N, M = bracket(E(H), X*H), bracket(E(H), H)
S = expand((M*X-N)*H)
eq(bracket(A, E(S)), v**4*(2*k*u - 3*l*v + u*v)*resultant(D,H,X)/72)
ls = {l:u*(2*k+v)/(3*v)}
eq(N.subs(ls), -u*v*(v-k)**2/18)
eq(M.subs(ls), -(v-k)**2*(u**2-6*v)/18)
eq(bracket(A, X*S).subs(ls), -u*v**2*(v-k)**3*(2*u**2-9*v)/648)
eq(bracket(A, S).subs(ls), -v*(v-k)**3*(u**2-6*v)*(2*u**2-9*v)/648)
eq(Poly(A/X**2, X).discriminant(), (2*u**2-9*v)/18)
print('Checked the unspecialized quadratic-remainder determinant and its resultant factor.')
print('Checked the exact third- and fourth-clock numerators and denominators on the admissible relation.')
print('The double-root boundary is precisely 2u^2-9v=0; otherwise the two putative clocks agree.')
