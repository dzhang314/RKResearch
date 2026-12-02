"""Exact fixed-root receipts for the earliest binary p=a escaping four/three chart."""
from itertools import permutations
from sympy import Poly, expand, factor, symbols

X, S, Z, V = symbols("X S Z V")
D5 = 132*X**5-330*X**4+300*X**3-120*X**2+20*X-1


def stage_seven():
    """Characteristic-zero calibration and elimination of actual taps."""
    vp = S**2*(2-S)
    a5 = S**2*(S-1)*(S-2)/4
    ap = S**2*(S-1)/12
    a3 = S**2*(S-1)/3
    assert factor((a3+16*ap-S**5/5-4*(ap-a5)/5)/vp
                  -(S*S+S-3)/5) == 0
    a6 = (Z-2)*(V+Z**2*(Z-2))/(4*S*(S-1)*(S-2))
    b1 = (Z**2-V)/2-S*a6
    b2 = (Z**3-V)/3-S**2*a6
    ap, a3 = (b2-b1)/2, 2*b1-b2
    W = -a3+(S-2)*vp*a6+(1-Z)*V
    residue = a3+16*ap+S**4*a6-Z**5/5+W/5-(Z**2+Z-3)*V/5
    assert factor(residue+(Z-S)*(Z-2)*(V+Z**2*(Z-2))/5) == 0


def replay(prime):
    def px(z):
        return Poly(z, X, modulus=prime)

    def ps(z):
        return Poly(z, S, modulus=prime)

    roots = [z for z in range(1, prime) if not px(D5).eval(z)]
    assert len(roots) == px(D5).degree() == 5 and 1 not in roots

    def integ(z, upper):
        return sum(v*pow(j[0]+1, -1, prime)*pow(upper, j[0]+1, prime)
                   for j, v in Poly(z, X).terms()).expand()

    products = [1]*8
    for a, e in permutations(roots, 2):
        t = a*pow(2, -1, prime) % prime
        assert t not in [0, a, e, 1] and t not in roots
        P = px(1)
        for beta in roots:
            if beta not in (a, e):
                P *= px(X-beta)
        Q = px(X*(X-a)*(X-e))
        F = P*Q

        # H is the fixed quadratic for the four other head labels.
        H = px(0)
        for beta in roots:
            if beta in (a, e):
                continue
            l = P.exquo(px(X-beta))
            omega = (integ(F.as_expr(), e)*integ((Q*l).as_expr(), a)
                     -integ(F.as_expr(), a)*integ((Q*l).as_expr(), e)) % prime
            assert omega
            products[0] = products[0]*omega % prime
            v = beta*(beta-e)*pow(int(omega*l.eval(beta)), -1, prime)
            H += l.mul_ground(v)

        C = 4*t**3*P + P.eval(a)*px(X**2*(a-X))
        assert C.degree() == 3
        C = C.monic()
        M = ps(C.as_expr().subs(X, S))

        def unit(f, slot):
            f = f.rem(M)
            r = int(M.resultant(f)) % prime
            assert r, (prime, a, e, slot, f)
            products[slot] = products[slot]*r % prime
            return f

        def at_s(f):
            return ps(f.as_expr().subs(X, S)).rem(M)

        def quo_s(coeff):
            out = [ps(0)]*(len(coeff)-1)
            out[-1] = coeff[-1]
            for j in range(len(out)-2, -1, -1):
                out[j] = (coeff[j+1]+ps(S)*out[j+1]).rem(M)
            assert (coeff[0]+ps(S)*out[0]).rem(M).is_zero
            return out

        c0, c1, c2 = quo_s([ps(C.nth(j)) for j in range(4)])
        assert c2.is_one

        # Physical 8, or 9 with a true half-clock peer in slot 8.
        hull = X*(X-t)*(X-a)*(X-S)
        d0 = ps(integ(hull, e))
        d1 = ps(integ(X*hull, e))
        assert d0.degree() == d1.degree() == 1
        r = (d1*unit(d0, 1).invert(M)).rem(M)
        unit(r*r+c1*r+c0, 2)

        # Actual g moments determine the origin and half-clock taps,
        # or the marked group value if the half-clock has a second peer.
        gt = int(P.eval(t)+P.eval(a)*pow(4, -1, prime)) % prime
        ht = integ(X*(X-a)*P.as_expr(), e)*pow(t*(t-a), -1, prime)
        ha = (integ(X*P.as_expr(), e)-t*ht)*pow(a, -1, prime)
        tap_t = int(ht*pow(gt, -1, prime)) % prime
        tap_0 = int((integ(P.as_expr(), e)-ht-ha)*pow(int(P.eval(0)), -1, prime)) % prime

        # Physical 9 with no extra half-clock donor: solve its two exact
        # scalar linear equations for the unknown monic quadratic hull.
        rows = []
        for f, z, tap in [
            (X*(X-a)*(X-S), t, tap_t), ((X-t)*(X-a)*(X-S), 0, tap_0)
        ]:
            rows.append([ps(integ(f*X**k, e)-tap*f.subs(X, z)*z**k) for k in range(3)])
        (a0, a1, a2), (b0, b1, b2) = rows
        iv = unit(a0*b1-b0*a1, 3).invert(M)
        q0 = ((a1*b2-b1*a2)*iv).rem(M)
        q1 = ((b0*a2-a0*b2)*iv).rem(M)
        u0, u1 = q0-c0, q1-c1
        unit(u0*u0-c1*u0*u1+c0*u1*u1, 4)

        # Physical 10: derive the actual degree-four head hull and
        # test for a second root of the same cubic as physical 6.
        def contact(f):
            return (integ((px(X-a)*f).as_expr(), e)
                    +a*tap_0*f.eval(0)-tap_t*(t-a)*f.eval(t)) % prime

        xp = px(X)*P
        lP, lH, lx = [contact(f) for f in (P, H, xp)]
        psP, psH, psx = [at_s(f) for f in (P, H, xp)]
        iv = unit(psP.mul_ground(lH)-psH.mul_ground(lP), 5).invert(M)
        shift = ((-psx.mul_ground(lH)+psH.mul_ground(lx))*iv).rem(M)
        scale = ((psx.mul_ground(lP)-psP.mul_ground(lx))*iv).rem(M)
        B = [ps(xp.nth(j))+shift.mul_ground(P.nth(j))+scale.mul_ground(H.nth(j))
             for j in range(5)]
        b0, b1, b2, b3 = quo_s(B)
        assert b3.is_one
        # Remainder of this monic cubic modulo C/(X-S).
        u0 = b0-b2*c0+b3*c0*c1
        u1 = b1-b2*c1+b3*(c1*c1-c0)
        unit(u0*u0-c1*u0*u1+c0*u1*u1, 6)
        products[7] = products[7]*gt % prime
    print(prime, products)


if __name__ == "__main__":
    stage_seven()
    for p in (1373, 491):
        replay(p)
