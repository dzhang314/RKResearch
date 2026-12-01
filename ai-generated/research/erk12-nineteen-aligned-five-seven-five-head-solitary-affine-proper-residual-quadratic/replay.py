"""Replay two residue-ring certificates for the true quadratic E_3 case."""
import json
import sys
from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

P = 43
D = [-1, 20, -120, 300, -330, 132]

def revquo(a, z):
    """Divide by the monic linear X-z, verifying the constant remainder."""
    q = [a[-1]]
    for c in reversed(a[1:-1]):
        q.append(c + z*q[-1])
    assert a[0] + z*q[-1] == 0
    return q[::-1]

def ev(f, x):
    a = 0
    for b in reversed(f):
        a = a*x + b
    return a

def hom(f, u, v):
    return sum(w*u**i*v**(len(f)-1-i) for i, w in enumerate(f))

def checks(xi):
    assert ev(D, xi) % P == 0
    Fp = fmpz_mod_poly_ctx(P)
    H = revquo([Fp(a)/132 for a in D], Fp(xi))
    S = Fp([9*int(H[0][0]), 36*int(H[1][0]), 120*int(H[2][0]),
            360*int(H[3][0]), 1000]).monic()
    assert S.degree() == 4 and S.is_irreducible()
    F = fq_default_ctx(modulus=S, var='t')
    K = fq_default_poly_ctx(F)
    zero, one, t, h = K([]), K([F.one()]), K([F.gen()]), K.gen()
    p = 2*t
    H = [K([F(int(a[0]))]) for a in H]
    Hp, Ht = ev(H, p), ev(H, t)
    assert Hp.degree() == Ht.degree() == 0 and t != 0
    Cp = Hp+t*ev([i*a for i, a in enumerate(H) if i], p)
    singular = Cp-4*t**4/3
    singular_inverse = one/singular
    assert singular*singular_inverse == one

    # B=4t²C, a=Z/B, ρ=d/B. All ensuing operations are polynomial.
    B = 4*t**2*(t*Hp-h*Cp)
    Z = 3*Hp**2-4*t**3*h*Hp
    d = p*B-Z
    D4 = [t**3*(h-t)*a for a in H]
    D4[2] -= Ht*(h-p)*p
    D4[3] -= Ht*(2*p-h)
    D4[4] += Ht
    eq = hom(D4, d, B)
    assert eq == t**3*(h-t)*hom(H, d, B) - (h*B-Z)*Ht*d**2*Z
    # Synthetic quotient scaled by B³. We do not drop the evaluation
    # constraint eq=0; without it the same formula gives a quotient plus remainder.
    D3 = [sum(D4[i+j+1]*d**j*B**(3-j) for j in range(4-i)) for i in range(4)]
    lam = [4*t**3*Z*Hp*h-3*p*Hp**2*B, 3*Hp**2*B]
    R = [h-p, one]
    W = [20*t*t, -15*t, 3*one]

    def mul(f, g):
        z = [zero]*(len(f)+len(g)-1)
        for i, a in enumerate(f):
            for j, b in enumerate(g):
                z[i+j] += a*b
        return z

    def rem(a, m):
        a = list(a)
        k = len(m)-1
        for i in range(len(a)-1, k-1, -1):
            u = a[i]/m[-1]
            for j, c in enumerate(m[:k]):
                a[i-k+j] -= u*c
        return a[:k]+[zero]*max(0, k-len(a))

    e = [a-b for a, b in zip(mul(H, lam),
          [Hp**2*a for a in mul(mul(mul(R, [zero, one]), W), [-d, B])])]
    assert len(e) == 6 and not e[-1]
    q = revquo(revquo(e[:5], p), p)
    k4 = [a/(i+1) for i, a in enumerate(mul([zero, -p, one], D3)) if i]
    q2 = mul([p*p, -2*p, one], q)
    cols = [rem(a, [zero]+W) for a in [q2, [zero]+q2, mul(k4, lam)]]
    a,b,c,u,v,w,x,y,z = [v for row in cols for v in row]
    omega = a*(v*z-w*y)-b*(u*z-w*x)+c*(u*y-v*x)
    assert eq.degree() == 5 and omega.degree() == 10
    unit, s, v = eq.xgcd(omega)
    assert unit == 1 and s*eq+v*omega == 1
    assert s.degree() < 10 and v.degree() < 5
    feq, fome = eq.leading_coefficient(), omega.leading_coefficient()
    assert feq*(1/feq) == 1 and fome*(1/fome) == 1

    def cf(a):
        q = a.polynomial()
        return [int(q[i]) for i in range(4)]

    def cp(a, n):
        return [cf(a[i]) for i in range(n)]

    polynomials = [cp(a,n) for a,n in zip((eq,omega,s,v), (6,11,10,5))]
    return (xi, [int(S[i]) for i in range(4)], [cf(singular[0]),cf(singular_inverse[0])],
            polynomials, [cf(1/feq), cf(1/fome)])

def main():
    bank = [checks(i) for i in (22, 42)]
    for xi, s, ss, pp, uu in bank:
        print(f'ξ={xi} mod 43: t modulus low coefficients {s}; singular unit and '
              f'degree-5/10 Bézout pass; h leaders {pp[0][-1]}, {pp[1][-1]}', file=sys.stderr)
    if '--json' in sys.argv:
        print(json.dumps(bank, separators=(',',':')))

if __name__ == '__main__':
    main()
