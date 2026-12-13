#!/usr/bin/env python3
"""One exact unrun probe of residue pair (69,101); standard library only."""
import json
from math import comb, isqrt

MOD = 643
ROOTS = (69, 101, 265, 322, 379, 543, 575)
ROLE = (69, 101)
Z0, Z1, X = (), (1,), (0, 1)
N1, N2 = 10, 13
D1_MAX, CROSS_MAX, D2_EXACT = 48, 61, 65
NUM_CAP, BEZOUT_CAP = 119, 130
SAMPLE_W = (2, 3, 4)


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def trim(a):
    a = list(a)
    while a and not a[-1]:
        a.pop()
    return tuple(a)


def c(n):
    n %= MOD
    return (n,) if n else Z0


def deg(a):
    return len(a) - 1


def coefficient(a, j):
    return a[j] if j < len(a) else 0


def add(a, b):
    return trim((coefficient(a, j) + coefficient(b, j)) % MOD
                for j in range(max(len(a), len(b))))


def scale(a, k):
    return trim((k * x) % MOD for x in a)


def sub(a, b):
    return add(a, scale(b, -1))


def mul(a, b):
    if not a or not b:
        return Z0
    u = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                u[i + j] += x * y
    return trim(x % MOD for x in u)


def product(*args):
    r = Z1
    for a in args:
        r = mul(r, a)
    return r


def value(a, x):
    r = 0
    for ai in reversed(a):
        r = (r * x + ai) % MOD
    return r


def divmod_poly(a, b):
    require(bool(b), "nonzero polynomial divisor")
    if len(a) < len(b):
        return Z0, a
    q = [0] * (len(a) - len(b) + 1)
    r = list(a)
    inv = pow(b[-1], -1, MOD)
    while len(r) >= len(b):
        d = len(r) - len(b)
        t = r[-1] * inv % MOD
        q[d] = t
        for j, bj in enumerate(b):
            r[d + j] = (r[d + j] - t * bj) % MOD
        while r and r[-1] == 0:
            r.pop()
    return trim(q), tuple(r)


def rem(a, b):
    return divmod_poly(a, b)[1]


def exact(a, b, label):
    q, r = divmod_poly(a, b)
    require(not r and mul(q, b) == a, label)
    return q


def egcd_checked(a, b, label):
    r, s = a, b
    u, v, x, y = Z1, Z0, Z0, Z1
    while s:
        q, t = divmod_poly(r, s)
        r, s, u, x, v, y = s, t, x, sub(u, mul(q, x)), y, sub(v, mul(q, y))
    if r:
        leader = pow(r[-1], -1, MOD)
        r, u, v = scale(r, leader), scale(u, leader), scale(v, leader)
        exact(a, r, label + ": left quotient")
        exact(b, r, label + ": right quotient")
    p1, p2 = mul(u, a), mul(v, b)
    require(max(deg(p1), deg(p2)) <= BEZOUT_CAP, label + ": Bezout cap")
    require(add(p1, p2) == r, label + ": Bezout multiply-back")
    return r, u, v


def gcd_checked(a, b, label):
    return egcd_checked(a, b, label)[0]


class Bi:
    """Polynomial in z with normalized F_MOD[w] coefficients."""

    def __init__(self, coeffs=()):
        self.a = trim(coeffs)

    @staticmethod
    def coerce(n):
        return n if isinstance(n, Bi) else Bi((c(n),))

    def coeff(self, j):
        return self.a[j] if j < len(self.a) else Z0

    def __add__(self, other):
        other = Bi.coerce(other)
        return Bi(add(self.coeff(j), other.coeff(j))
                  for j in range(max(len(self.a), len(other.a))))

    __radd__ = __add__

    def __neg__(self):
        return Bi(scale(a, -1) for a in self.a)

    def __sub__(self, other):
        return self + (-Bi.coerce(other))

    def __rsub__(self, other):
        return Bi.coerce(other) + (-self)

    def __mul__(self, other):
        other = Bi.coerce(other)
        if not self.a or not other.a:
            return Bi()
        u = [Z0] * (len(self.a) + len(other.a) - 1)
        for i, a in enumerate(self.a):
            for j, b in enumerate(other.a):
                u[i + j] = add(u[i + j], mul(a, b))
        return Bi(u)

    __rmul__ = __mul__

    def __pow__(self, n):
        require(isinstance(n, int) and n >= 0, "nonnegative exponent")
        r, a = Bi.coerce(1), self
        while n:
            if n & 1:
                r = r * a
            n >>= 1
            if n:
                a = a * a
        return r

    def degrees(self):
        return max((deg(a) for a in self.a), default=-1), deg(self.a)

    def at_w(self, w):
        return trim(value(a, w) for a in self.a)

    def at_z_mod(self, z, modulus):
        r = Z0
        for a in reversed(self.a):
            r = rem(add(a, mul(r, z)), modulus)
        return r


def make_inputs():
    require(all(MOD % d for d in range(2, isqrt(MOD) + 1)), "literal prime")
    require(len(set(ROOTS)) == 7 and all(ROOTS), "seven simple nonzero labels")
    legendre = trim(((-1) ** (7 - j) * comb(7, j) * comb(7 + j, j)
                     * pow(comb(14, 7), -1, MOD)) % MOD for j in range(8))
    require(product(*(((-u) % MOD, 1) for u in ROOTS)) == legendre,
            "literal shifted simple split")
    a, t = ROLE
    require(a != t and a in ROOTS and t in ROOTS, "one ordered role")
    inv = pow(a, -1, MOD)
    scaled = tuple((u * inv) % MOD for u in ROOTS if u not in ROLE)
    V = product(*(((-u) % MOD, 1) for u in scaled))
    require(deg(V) == 5 and V[-1] == 1 and V[0] and value(V, 1),
            "monic quintic with unit endpoint residues")

    w, z = Bi((X,)), Bi((Z0, Z1))
    g, h, k, j = 5 - 7*w, 2 - 3*w, 5*w - 3, 1 - 2*w
    s, D = g*z, 21*k
    pn = 3*(1-w) - 2*j*z
    T, K = 2*pn - 3*h, 1 - 3*w - 2*k*z
    bn = g*(3 - 14*h*z)
    ell = h*(21*k*g + 28*j)
    mid, low = -(42*k*h + 6*j), 9*k
    Q = ell*z**2 + mid*z + low
    require(ell.a == (7*h*(-105*w**2 + 130*w - 41)).a,
            "quadratic leader formula")
    require(Q.degrees() == (3, 2), "quadratic cap")
    B0 = (K*w*(D*(3*w**2 - 4*s*w) + 6*bn)
          + 2*(1-w)*(pn - 3*K)*(D*(w**2 - s*w) + bn))
    rho1 = T*D*g*(1-w)**2*(3+2*z)
    rhoN = w*rho1 + (7*pn-6*h)*B0

    D2 = D**2
    # Coefficients of X and 1 in D^2 rem(X^i, X^2-s X+b).
    powers = (
        (0, D2),
        (D2, 0),
        (D2*s, -D*bn),
        (D2*s**2-D*bn, -D*s*bn),
        (D2*s**3-2*D*s*bn, -D*s**2*bn+bn**2),
        (D2*s**4-3*D*s**2*bn+bn**2, -D*s**3*bn+2*s*bn**2),
    )
    v1 = sum(V[i]*powers[i][0] for i in range(6))
    v0 = sum(V[i]*powers[i][1] for i in range(6))
    Lb = s*(4*bn-D*s**2)
    Cb = bn*(D*s**2-3*bn)
    Astar = (s*rho1-rhoN)*D*Lb+rho1*Cb
    Bstar = -rho1*bn*Lb-rhoN*Cb
    F1 = v1*Bstar-v0*Astar
    yn = g*h*z
    vy = sum(V[i]*yn**i*pn**(5-i) for i in range(6))
    I = 3*D*yn**4-4*s*D*yn**3*pn+6*bn*yn**2*pn**2
    F2 = v1*(yn*rho1-pn*rhoN)*I-Astar*D*vy
    for F, (dw, dz) in ((F1,(17,N1)), (F2,(22,N2))):
        ow, oz = F.degrees()
        require(ow <= dw and oz <= dz, "determinant bidegree")
    guards = dict(w=w, one_minus_w=1-w, g=g, h=h, D=D, P=pn, T=T, K=K,
                  three_plus_2z=3+2*z, rho1=rho1, Y_N=yn)
    return V, Q, F1, F2, guards


def verify_quadratic_remainder(F, n, A, B, L, M, N, powers):
    r = list((F * Bi((powers[n-1],)) - Bi((B, A))).a)
    while len(r) >= 3:
        top = exact(r[-1], L, "quadratic remainder leading quotient")
        j = len(r) - 3
        for i, aa in enumerate((N, M, L)):
            r[j+i] = sub(r[j+i], mul(top, aa))
        while r and not r[-1]:
            r.pop()
    require(not trim(r), "quadratic remainder multiply-back")


def contract(Q, F1, F2, V):
    N, M, L = (Q.coeff(i) for i in range(3))
    require(deg(L) == 3 and L[-1] == 2205 % MOD, "L degree and leader")
    lp = [Z1]
    for _ in range(N2):
        lp.append(mul(lp[-1], L))
    U, W = [Z0, Z1], [Z0, Z0]
    for d in range(1, N2):
        U.append(sub(mul(L, W[d]), mul(M, U[d])))
        W.append(scale(mul(N, U[d]), -1))

    def lin(F, n):
        A, B = Z0, mul(F.coeff(0), lp[n-1])
        for d in range(1, n+1):
            term = mul(F.coeff(d), lp[n-d])
            A, B = add(A, mul(U[d], term)), add(B, mul(W[d], term))
        verify_quadratic_remainder(F, n, A, B, L, M, N, lp)
        return A, B

    a, b = lin(F1, N1)
    cc, d = lin(F2, N2)
    require(max(deg(a), deg(b)) <= 44 and max(deg(cc), deg(d)) <= 58,
            "cleared linear coefficient caps")

    def norm(A, B):
        return add(sub(product(L, B, B), product(M, A, B)), product(N, A, A))

    cross = add(sub(scale(product(L, b, d), 2),
                    mul(M, add(mul(a, d), mul(b, cc)))),
                scale(product(N, a, cc), 2))
    numerators = (norm(a, b), cross, norm(cc, d))
    require(max(map(deg, numerators)) <= NUM_CAP, "norm numerator cap")
    R1, R12, R2 = tuple(exact(n, lp[k], "norm quotient " + tag)
                        for n, k, tag in zip(numerators, (9, 9, 12), ("1", "12", "2")))
    require(deg(R1) <= D1_MAX and deg(R12) <= CROSS_MAX and deg(R2) == D2_EXACT,
            "resultant degree gates")
    coeff = (-2 * pow(25, -1, MOD) * value(V, 1) * (-6615)
             * pow(105, 3, MOD) * pow(-3, 5, MOD)) % MOD
    expected = L[-1]**N2 * coeff**2 % MOD
    require(expected and R2[-1] == expected, "exact full R2 leader")
    return R1, R12, R2, L, M, N, expected


def sylvester_2(f, g, n):
    """Independent padded scalar resultant, first polynomial of degree two."""
    require(deg(f) <= 2 and deg(g) <= n, "Sylvester shape")
    f = [coefficient(f, j) for j in (2,1,0)]
    g = [coefficient(g, j) for j in range(n, -1, -1)]
    size = n + 2
    A = [[0]*i+f+[0]*(n-i-1) for i in range(n)]
    A += [[0]*i+g+[0]*(1-i) for i in range(2)]
    answer = 1
    for i in range(size):
        hit = next((j for j in range(i,size) if A[j][i]), None)
        if hit is None:
            return 0
        if hit != i:
            answer = -answer
            A[i], A[hit] = A[hit], A[i]
        pivot = A[i][i]
        answer = answer*pivot % MOD
        inv = pow(pivot, -1, MOD)
        for j in range(i+1,size):
            f = A[j][i]*inv % MOD
            for k in range(i+1,size):
                A[j][k] = (A[j][k] - f*A[i][k]) % MOD
            A[j][i] = 0
    return answer % MOD


def check_samples(Q, F1, F2, R1, R12, R2, L):
    ledger = []
    for w in SAMPLE_W:
        q, f1, f2 = Q.at_w(w), F1.at_w(w), F2.at_w(w)
        r1, r12, r2 = (value(R,w) for R in (R1,R12,R2))
        require(sylvester_2(q,f1,N1) == r1 and sylvester_2(q,f2,N2) == r2,
                "scalar padded resultants")
        for tau in (1,2):
            require(sylvester_2(q,add(f1,scale(f2,tau)),N2)
                    == (value(L,w)**3*r1 + tau*r12 + tau**2*r2) % MOD,
                    "scalar joint resultant coefficient check")
        ledger.append([w,r1,r12,r2])
    return ledger


def ground_z_roots(q):
    if deg(q) == 1:
        return [(-q[0] * pow(q[1],-1,MOD)) % MOD]
    if deg(q) != 2:
        return []
    cc,b,a = q
    d = (b*b-4*a*cc) % MOD
    # MOD == 3 modulo 4. If d is not a square, keep the quadratic.
    r = pow(d,(MOD+1)//4,MOD)
    if r*r % MOD != d:
        return []
    inv = pow(2*a,-1,MOD)
    return sorted({((-b-r)*inv)%MOD,((-b+r)*inv)%MOD})


def residue_support(Q,F1,F2,guards,R1,R12,R2,L,M,N):
    first,u1,v1 = egcd_checked(R1, R12, "first joint gcd")
    raw,u2,v2 = egcd_checked(first, R2, "complete joint gcd")
    require(raw and deg(raw) <= D2_EXACT, "nonzero raw gcd")
    proper, mass = raw, Z1
    for _ in range(D2_EXACT+1):
        part = gcd_checked(proper, L, "quadratic leader split")
        if deg(part) == 0:
            break
        proper = exact(proper, part, "quadratic leader support quotient")
        mass = mul(mass, part)
    else:
        raise ArithmeticError("quadratic leader splitting cap")
    require(mul(proper, mass) == raw, "no loss in split of raw gcd")

    derivative = trim(i*L[i] % MOD for i in range(1,len(L)))
    require(gcd_checked(L,derivative,"squarefree quadratic leader") == Z1,
            "quadratic leader squarefree in the fixed field")
    unit, invM, invL = egcd_checked(M, L, "linear crop inverse")
    require(unit == Z1, "linear crop really has nonzero linear coefficient")
    J = rem(scale(mul(N,invM),-1), L)
    require(not rem(add(mul(M,J),N),L), "linear crop substitution")
    f1drop, f2drop = (F.at_z_mod(J,L) for F in (F1,F2))
    drop = gcd_checked(gcd_checked(L, f1drop, "first linear crop gcd"),
                       f2drop, "complete linear crop gcd")
    exact(mass, drop, "linear crop contained in unsaturated support")
    projection = mul(proper,drop)
    require(projection and deg(projection) <= D2_EXACT, "projection cap")
    represented, wrows = projection, []
    # Exactly MOD Horner reads of this one projected support polynomial.
    # Non-ground-field factors remain in the printed cofactor.
    for w in range(MOD):
        if value(projection,w):
            continue
        linear = ((-w)%MOD,1)
        count = 0
        while not value(represented,w):
            represented = exact(represented,linear,"split ground-field residue")
            count += 1
        q, f1, f2 = (f.at_w(w) for f in (Q,F1,F2))
        zpoly = gcd_checked(gcd_checked(q,f1,"direct first z crop"),
                            f2,"direct common z crop")
        require(1 <= deg(zpoly) <= 2, "common z in the direct crop")
        drops = {}
        for tag, p in guards.items():
            bad = gcd_checked(zpoly,p.at_w(w),"annotate residue guard "+tag)
            if deg(bad) > 0:
                drops[tag] = bad
        wrows.append(dict(w=w,multiplicity_in_retained_projection=count,
                          quadratic_leader_nonzero=bool(value(L,w)),
                          common_z_poly=zpoly,common_ground_z=ground_z_roots(zpoly),
                          vanishing_guards_z_factors=drops))
    return dict(first_joint_gcd=first, raw_gcd=raw, proper_gcd=proper,
                joint_bezout_witnesses=((u1,v1),(u2,v2)),
                quadratic_leader_mass=mass,
                linear_crop_inverse_witness=(invM,invL),
                linear_crop_J=J, linear_crop_remainders=(f1drop,f2drop),
                linear_crop_gcd=drop, joint_residue_projection=projection,
                ground_w_rows=wrows, retained_non_ground_w_cofactor=represented)


def main():
    V,Q,F1,F2,guards = make_inputs()
    R1,R12,R2,L,M,N,leader = contract(Q,F1,F2,V)
    samples = check_samples(Q,F1,F2,R1,R12,R2,L)
    support = residue_support(Q,F1,F2,guards,R1,R12,R2,L,M,N)
    print(json.dumps(dict(prime=MOD,role=ROLE,roles_tested=1,roots=ROOTS,
                          nominal_quintic=V,resultants=(R1,R12,R2),
                          resultant_degrees=tuple(map(deg,(R1,R12,R2))),
                          R2_leader=leader,three_norm_multiply_backs=True,
                          scalar_sylvester_ledger=samples,
                          all_quotient_and_bezout_checks=True,
                          support=support,coefficients="ascending"),
                     sort_keys=True,separators=(",",":")))


if __name__ == "__main__":
    main()
