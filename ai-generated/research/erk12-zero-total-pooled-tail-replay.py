from itertools import permutations, combinations

p = 239
roots = (61, 99, 120, 141, 179)
D5 = (-1, 20, -120, 300, -330, 132)


def ev(f, x):
    s = 0
    for c in reversed(f):
        s = (s*x+c) % p
    return s


def hull(points):
    f = [1]
    for x in points:
        f = [(u-x*v) % p for u, v in zip([0]+f, f+[0])]
    return f


def inv(x):
    return pow(x % p, -1, p)


def prod(values):
    out = 1
    for v in values:
        assert v % p
        out = out*v % p
    return out


assert D5[-1] % p and all(
    ev(D5, x) == 0 and ev([i*D5[i] for i in range(1, 6)], x)
    for x in roots
)
assert tuple(sorted((1-x) % p for x in roots)) == roots
# -42 beta F0'(1-y): the (X-1) factor in the full Lobatto cardinal
# cancels beta/F0', so this is +42 times its undivided numerator moment.
B = {}
for y in roots:
    x = (1-y) % p
    f = hull((0, 1, *(z for z in roots if z != x)))
    B[y] = 42*D5[-1]*sum(t*inv(k) for k, t in enumerate(f, 1)) % p
assert tuple(B.values()) == (114, 30, 188, 30, 114)


def root_case(a, u, t, y):
    return (y*(a-u)*(a-t)+(y-a)*u*t) % p


r1 = [root_case(a, u, t, y) for a, u, t in permutations(roots, 3)
      for y in (*roots, 1) if y != a]


def integral(a, q_reflected):
    q = 1-q_reflected
    A = 1-a
    b, c, d = (q*q*inv(2) % p, q**3*inv(3) % p, q**4*inv(4) % p)
    return b, (A*b-c) % p, (A*A*b-2*A*c+d) % p


def density(a, y, c=None):
    f = y*y*(6*y*y-15*a*y+10*a*a)
    if c is not None:
        f -= 30*y*(y-a)**2*(y-c)
    return B[y]*f % p


def row(a, y, c=None):
    v = density(a, y, c)
    z = y-a
    return (v*z, v*z*z, v-density(a, a))


def small(a, c, d, q, marked):
    (x, y, z), (u, v, w) = row(a, c), row(a, d, c if marked else None)
    h, f, g = integral(a, q)
    return (x*(v*h-w*g)-y*(u*h-w*f)+z*(u*g-v*f)) % p


pairs = [[], []]
for a in roots:
    other = tuple(x for x in roots if x != a)
    for c, d in combinations(other, 2):
        for q in other:
            if q not in (c, d):
                pairs[0].append(small(a, c, d, q, False))
    for c, d in permutations(other, 2):
        for q in other:
            if q not in (c, d):
                pairs[1].append(small(a, c, d, q, True))


def P5(a, c, d):
    f = hull((a, a*inv(2) % p, c, d))
    return [0]+[v*inv(k+2) % p for k, v in enumerate(f)]


def equal(a, c, d, q):
    I0, I1, I2 = integral(a, q)

    def rp(y):
        t = y-a
        return ((1-t*I0*inv(I1)) % p, (t*t-t*I2*inv(I1)) % p)
    rc = rp(c)
    leader = density(a, c)*rc[1] % p
    z = (density(a, a)-density(a, c)*rc[0])*inv(leader) % p
    p5 = P5(a, c, d)
    ha, hc, hd = [ev(rp(y), z)*B[y]*ev(p5, y) % p for y in (a, c, d)]
    dirty = ((c-d)*ha-(a-d)*hc) % p
    clean = ((c-d)*ha+(d-a)*hc+(a-c)*hd) % p
    return I1, leader, dirty, clean


guard, cols = [], [[], [], [], []]
fallback = []
for a, c, d in permutations(roots, 3):
    guard.append(ev(P5(a, c, d), c))
    for q in roots:
        if q in (a, c):
            continue
        I1, leader, dirty, clean = equal(a, c, d, q)
        cols[0].append(I1)
        cols[1].append(leader)
        cols[2].append(dirty)
        if q != d:
            if not clean:
                clean = equal(*((1-x) % p for x in (a,c,d,q)))[3]
                fallback.append(clean)
            cols[3].append(clean)

r1_out = (len(r1), prod(r1))
pairs_out = [(len(a), prod(a)) for a in pairs]
cols_out = [(len(a), prod(a)) for a in cols]
guard_out = (len(guard), prod(guard))
assert r1_out == (300, 101)
assert pairs_out == [(60, 149), (120, 134)]
assert cols_out == [(180, 44), (180, 116), (180, 107), (120, 180)]
assert fallback == [98, 73]
assert guard_out == (60, 4)
print(p, r1_out, pairs_out, cols_out, fallback, guard_out)
