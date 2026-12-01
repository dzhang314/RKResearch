"""Exact identities and finite quotient ranks for the four-before-return cap."""
from sympy import Matrix, Poly, Rational as Q, div, expand, rem, symbols

t, v, d, f, g, k, gamma = symbols("t v d f g k gamma")
a0, a1, a2, a3, c1, c2, c3, c4 = symbols("a0 a1 a2 a3 c1 c2 c3 c4")
p, q, s, e1, e2, e3, e4 = symbols("p q s e1 e2 e3 e4")


def check(a, b=0):
    assert expand(a-b) == 0


def euler(P, n):
    return sum(a*t**j/(j+n) for (j,), a in Poly(P, t).terms())


def J(P):
    return t*euler(P, 1)


def rank_det(A, items):
    vectors = []
    for P in items:
        pp = Poly(rem(P, A, t), t)
        vectors.append(Matrix([pp.nth(i) for i in range(3)]))
    return Matrix.hstack(*vectors).det()


def transfer():
    L = t*(a0+a1*t+a2*t*t+gamma*t**3)
    C = t*(t**4+c1*t**3+c2*t*t+c3*t+c4)
    F = f+g*t+d*t*t
    L1 = t*L-gamma*C
    beta = Poly(L1, t).nth(4)
    L2 = t*L1-beta*C
    assert Poly(L1, t).degree() <= 4 and Poly(L2, t).degree() <= 4
    discrepancy = J(L)+L*F-(k+d*gamma*t)*C
    check((1-g)*J(L1)-d*J(L2)-(t+f)*J(L)
          +(k+(1-g)*gamma-d*beta)*J(C)+J(discrepancy))
    check(Poly(discrepancy.subs(f, 0), t).nth(1), -k*c4)
    print("Exact returned two-mark integration-by-parts identity and zero constant-quotient transfer.")


def quartic_rank():
    A = t**3+p*t*t+q*t+s
    U0, U1 = euler(A, 2), euler(A, 3)
    W = euler(U0, 2)
    check(euler(U0+A*(g+d*t), 2), W+g*U0+d*t*U1)
    ff = 9*p*p*s-p*q*q-18*q*s
    gg = 25*p*p*q+162*p*s-128*q*q
    check(rank_det(A, [U0, t*U0, t*U1]), -s*ff/21600)
    check(rank_det(A, [U0, t*U0, W]), -s*gg/144000)
    check(162*p*ff-(9*p*p-18*q)*gg, -9*q*(5*p*p-16*q)**2)
    check(A.subs({q: Q(5,16)*p*p, s: Q(25,864)*p**3}),
          (t+p/6)*(t+5*p/12)**2)
    print("Exact rank-two quotient tests reduce the four-clock height to the two normalized cubic shapes.")


def first_three_decoder():
    for A in [t**3+1, (t+Q(1,6))*(t+Q(5,12))**2]:
        U = euler(A, 2)
        av = A.subs(t, v)
        B, R = div(av*U-U.subs(t, v)*A, t-v, t)
        check(R)
        C = d*av*A+B
        check(Poly(C, t).nth(3), d*av)
        if A == t**3+1:
            check(B, -3*(t*t+t*v+v*v)/10)
            check(rank_det(C, [B, t*B, t*euler(B, 2)]), 9*v*v*av/2000)
        else:
            check(C, (12*t+5)**2*(12*v+5)**2*
                  (180*d*t*v+30*d*t+30*d*v+5*d-9)/3732480)
    print("Original D4 on the first three proper rows excludes both nonmonomial quotient branches.")


def power_four():
    P3 = t**3-e1*t*t+e2*t-e3
    inv3 = (t*t-e1*t+e2)/e3
    jj3 = t/5-e1/4+e2*inv3/3-(t-e1+e2*inv3)/2
    check(rem(J(t*P3)-t**4*jj3, P3, t))
    check(Poly(jj3, t).nth(2), -e2/(6*e3))
    P4 = t**4-e1*t**3+e2*t*t-e3*t+e4
    inv4 = (-t**3+e1*t*t-e2*t+e3)/e4
    jj4 = -t*t/3+3*e1*t/10-e2/4+e3*inv4/6
    check(rem(J(t*P4)-t**4*jj4, P4, t))
    check(Poly(jj4, t).nth(3), -e3/(6*e4))
    a,b,c,w = symbols("a b c w")
    pp3, pp4 = Poly((t-a)*(t-b)*(t-c),t), Poly((t-a)*(t-b)*(t-c)*(t-w),t)
    check(-pp4.nth(1), -pp3.nth(0)+w*pp3.nth(1))
    print("The actual D4/D5 scalar hulls exclude the monomial fourth-power height.")


if __name__ == "__main__":
    transfer()
    quartic_rank()
    first_three_decoder()
    power_four()
