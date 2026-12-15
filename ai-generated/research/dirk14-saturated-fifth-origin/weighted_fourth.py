#!/usr/bin/env python3
"""Exact guards and paired determinants for the weighted-fourth endpoint."""

import sympy as s
import scalar as base  # run the shared and pure checks once, then reuse their polynomials


def equal(left, right):
    return s.cancel(left - right) == 0


def check_fifth_pencil():
    b, x, c = base.b, base.z, base.c
    D, I, P0, t0, m = base.D, base.I, base.P, base.t, base.m
    F, L, Q2, p4 = (p.as_expr() for p in (base.F, base.L, base.Q2, base.P4))
    k, theta = s.symbols("k theta")
    den = 10 * (b - 2) * (2*b - 1)
    eta = D / den
    U, V = (base.J(p).as_expr() for p in (base.P4, base.P5))
    J = lambda p: s.integrate(p, x)
    assert equal(eta, s.Rational(1, 5) - m/4)
    assert equal(U - L*F, eta*x*p4)
    assert equal(Q2.subs(x, 1), 2*(2*b*b - 2*b + 1)/(5*D))
    assert equal(Q2.subs(x, b), 2*b*b*(b*b - 2*b + 2)/(5*D))
    assert equal(Q2.subs(x, c), -4*b*b*(b+1)**2*I/(5*D*D*P0))
    assert s.rem(base.num(c - (1+b)), I, b) == 0
    assert s.rem(base.num(t0 - c), I, b) == 0
    LP = x - c + (k-1)*L
    MP = (x*x-c*c)/2 - c*L/2 + (k-s.Rational(1, 2))*Q2
    R = (5*b*b-s.Rational(19, 10)*b)**2 + s.Rational(639, 100)*b*b - 5*b + 1
    assert s.expand(R) == 25*b**4 - 19*b**3 + 10*b*b - 5*b + 1
    ka = s.solve(LP.subs(x, 1), k)[0]
    kb = s.solve(LP.subs(x, b), k)[0]
    assert equal(MP.subs({x: 1, k: ka}), R/(30*(2*b-1)*(5*b**3-6*b*b+4*b-1)))
    assert equal(MP.subs({x: b, k: kb}), b**6*R.subs(b, 1/b)/(30*(b-2)*(b**3-4*b*b+6*b-5)))
    K = (k-1)*eta
    slope = K - k*s.diff(LP, x)
    constant = k*(c+(k-1)*m*t0)
    assert equal(slope, -(4*k+1)*(3*(b-1)**2*k+D)/den)
    assert equal(constant, -2*b*k*(b+1)*((9*b*b-21*b+9)*k+D)/(den*D))
    A = s.cancel((V-Q2*F)/(x*p4))
    C = s.cancel(2*eta*(b-1)**2/P0)
    d0 = 2*t0-c
    assert equal(L*A-eta*Q2, C*(x-c)*(x-d0))
    assert equal(A, (5*D*x+3*b*(b+1))/(15*P0))
    T = -c*eta/2+(k-s.Rational(1, 2))*A
    P = F+k*p4
    assert equal(J(P)-LP*F, (k-1)*eta*x*p4)
    assert equal(J(x*P)-MP*F, T*x*p4)
    assert equal((Q2-theta*L)*K-LP*(A-theta*eta),
                 -(x-c)*(A+(k-1)*C*(x-d0)-theta*eta))
    assert equal(LP*T-K*MP, (x-c)*(
        (k-s.Rational(1, 2))*(A+(k-1)*C*(x-d0))-eta*(c+(k-1)*(x+c))/2))
    return x, c, k, eta, K, slope, constant, L, Q2, A, LP, MP, T


def check_terminal_determinant(data):
    x, c, k, eta, K, slope, constant, L, Q2, A, LP, MP, T = data
    ap = s.diff(A, x)
    theta = s.factor(-constant/slope)
    g = s.factor(((2*k-1)*theta-k*c)/(k-1))
    xi = s.factor(-LP.subs(x, g)/slope)
    L1 = MP-g*LP
    L2 = Q2-theta*L-xi*LP
    g_guard = s.factor(L1.subs(x, g)/(xi*g*(2*k-1)))
    assert equal(g_guard, slope*ap/(2*k))
    # Cubic with roots c,g and leading coefficient -A'/2 by the fifth pencil.
    # Its constant fixes the remaining root at g.
    at0 = lambda p: s.factor(p.subs(x, 0))
    constant = s.factor(at0(L2)*(at0(T)-g*K)
                        - at0(L1)*(at0(A)-theta*eta-xi*K))
    assert s.factor(2*constant/(ap*c*g)) == g


if __name__ == "__main__":
    check_terminal_determinant(check_fifth_pencil())
    print("Weighted-fourth compatibility, fifth pin, and terminal determinant: PASS")
