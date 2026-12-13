"""Held rank-one midpoint-only projection from pinned global TRIPLES."""
from hashlib import sha256
from itertools import combinations, permutations
from pathlib import Path
import resource
import signal
import sys

P = 47
MAX_PROJ = 44
RECEIPT = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-guarded-rank-zero-triangular-preprocessing/receipt.txt"
RECEIPT_SHA = "c6e36f2517137b9b4a8c2475cae232faeea52dbea825667146a67fe3de6ed90e"
LEDGER = "96f46b18a7543b1a0f7b12c96cb532f03f1619ea29844a2f45aa6688ff3ae0e3"
PINNED = [
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-marker-nonzero-rank-fixed-lines",
        "5ed693646cf04454676b25a36589d07d85b88c3abc15ffe2bb684c1a9880457a"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-guarded-rank-zero-triangular-preprocessing",
        "43d30e72169ff80a5be6d9e07dc14257f357de6c7b06856ae967be466169b26c"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-common-affine-scope-and-quadratic-target",
        "56f641cb948360249f484d930df30523ddebc29a7a0a1595acc8e059ea5e3348"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-scale-support-degree-1681-and-midpoint-target",
        "93b365eaf6c1a15f1b5b6726b6b515e83cfdd9d05f8fea59472c1da2b5a039c0"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-all-place-filled-unit",
        "047d8680db10962edf8176218a47da4bd7f9e85252be1eed76391cf87a8e0b27"
    ]
]
bytes_out = 0

def out(*args):
    global bytes_out
    line = " ".join(map(str, args)) + "\n"
    bytes_out += len(line.encode("ascii"))
    if bytes_out > 32*1024:
        raise SystemExit("OPEN stdout cap")
    print(line, end="", flush=True)

def timeout(_signum, _frame):
    raise SystemExit("OPEN time cap")

def hard(kind, val):
    _, hi = resource.getrlimit(kind)
    if hi != resource.RLIM_INFINITY:
        val = min(val, hi)
    resource.setrlimit(kind, (val, val))

def checked(path, digest):
    raw = path.read_bytes()
    assert sha256(raw).hexdigest() == digest, path
    return raw

def main():
    assert __debug__ and len(sys.argv) <= 2
    hard(resource.RLIMIT_AS, 1024**3)
    hard(resource.RLIMIT_FSIZE, 64*1024)
    signal.signal(signal.SIGALRM, timeout)
    signal.setitimer(signal.ITIMER_REAL, 10)
    base = Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).resolve().parent.parent
    for n, manifest in PINNED:
        d = base/n
        for row in checked(d/"SHA256SUMS", manifest).decode().splitlines():
            digest, f = row.split("  ", 1)
            checked(d/f, digest)
    rows = checked(base/RECEIPT, RECEIPT_SHA).decode("ascii").splitlines()
    assert rows[-1] == "READY guarded triangular preprocessing only " + LEDGER
    observed = [row for row in rows if row.startswith(("BASE ", "TRIPLES ", "TRI "))]
    assert len(observed) == 7
    assert sha256(("".join(row+"\n" for row in observed)).encode("ascii")).hexdigest() == LEDGER
    tag, hx = observed[1].split()
    raw = bytes.fromhex(hx)
    assert tag == "TRIPLES" and len(raw) == 324 and all(c < P for c in raw)

    from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx
    S = fmpz_mod_poly_ctx(P)
    zero, one, T = S(0), S(1), S([0,1])

    def quo(a, b):
        q, r = divmod(a, b)
        assert r.is_zero() and a == q*b
        return q

    def pack(g):
        return bytes(int(c)%P for c in g.coeffs())

    triple = [[[S(list(raw[i*108+j*36+k*12:i*108+j*36+(k+1)*12]))
                 for k in range(3)] for j in range(3)] for i in range(3)]
    for k in range(3):
        assert triple[0][0][k] == 2*triple[1][0][k] == 10*triple[2][0][k]
    assert any(not f.is_zero() for f in triple[0][0])
    D = S([-1,20,-120,300,-330,132])*pow(132,-1,P)
    assert D.degree() == 5 and D.is_monic()
    ell = quo(D, T-pow(2,-1,P))
    bs = [int(ell[i])%P for i in range(1,5)]
    aa = (int(ell[0])-int(D[1])*bs[3])%P
    assert (aa,*bs) == (2,4,44,45,1)
    e = [[mi*d-bs[2]*u-bs[3]*v for d,u,v in zip(*row, strict=True)]
         for mi,row in zip((aa,*bs[:2]), triple, strict=True)]
    assert all(len(v) == 3 and all(g.degree() <= 11 for g in v) for v in e)
    out("PAID original global TRIPLES and midpoint five reads", (aa,*bs))

    def det(matrix):
        n = len(matrix)
        assert 1 <= n <= 4 and all(len(row) == n for row in matrix)
        ans = zero
        for perm in permutations(range(n)):
            sign = sum(perm[i] > perm[j] for i in range(n) for j in range(i+1,n))
            term = one
            for i in range(n):
                term = term*matrix[i][perm[i]]
            ans = ans-term if sign%2 else ans+term
        return ans

    def degree(a):
        return max((i for i,v in enumerate(a) if not v.is_zero()), default=-1)

    projections = []
    logs = []
    for i, a in enumerate(e):
        if degree(a) == 0:
            projections.append(a[0])
            logs.append(("constant-row",i,a[0].degree()))
    de = det(e)
    assert de.degree() <= 33
    logs.append(("coefficient-determinant",de.degree()))
    if not de.is_zero():
        projections.append(de)
    for i,j in combinations(range(3),2):
        f,g = e[i],e[j]
        m,n = degree(f),degree(g)
        if min(m,n) <= 0:
            continue
        rows = []
        for a,k,s in ((f,m,n),(g,n,m)):
            for v in range(s):
                row = [zero]*(m+n)
                row[v:v+k+1] = a[:k+1]
                rows.append(row)
        h = det(rows)
        assert h.degree() <= 11*(m+n) <= MAX_PROJ
        logs.append(("pair-Sylvester",i,j,m,n,h.degree()))
        if not h.is_zero():
            projections.append(h)
    out("projection degrees", logs)
    if not projections:
        out("OPEN common horizontal support or all three polynomials zero")
        return
    H = projections[0].monic()
    for f in projections[1:]:
        H = H.gcd(f)
    assert H.is_monic() and 0 <= H.degree() <= MAX_PROJ
    assert all((f%H).is_zero() for f in projections)
    # The evaluated r-leader of canonical F is not read here; keep a superset.
    guard = T*(T-30)*(T-37)*(T*T+7*T+38)*D.compose(2*T)
    before = H.degree()
    if before:
        H = quo(H,H.gcd(guard.pow_mod(before,H)))
    assert H.is_monic() and H.gcd(guard).is_one()
    out("guarded projection", before, H.degree(), sha256(pack(H)).hexdigest())

    factors = []
    if H.degree():
        lc, factors = H.factor()
        assert int(lc) == 1
        factors = sorted(factors,key=lambda pair:(pair[0].degree(),pack(pair[0])))
    back, rad = one, one
    for h,k in factors:
        assert k > 0 and h.degree() > 0 and h.is_monic() and h.is_irreducible()
        assert h.gcd(h.derivative()).is_one() and h.gcd(rad).is_one()
        back, rad = back*h**int(k),rad*h
    assert back == H and rad.degree() <= MAX_PROJ and rad.gcd(guard).is_one()

    pairs = vertical = 0
    for h,_ in factors:
        d = h.degree()
        if d == 1:
            R = S
            alpha = -int(h[0])%P

            def at(f):
                return int(f(alpha))%P

            def wire(x):
                return bytes([int(x)%P])
        else:
            K = fq_default_ctx(modulus=h,var="a",fq_type="FQ_NMOD")
            R = fq_default_poly_ctx(K)

            def at(f):
                y = f%h
                return K([int(c) for c in y.coeffs()]) if not y.is_zero() else K(0)

            def wire(x):
                y = bytes(int(c)%P for c in x.to_list())
                assert len(y) <= d
                return y.ljust(d,b"\x00")

            assert at(T) == K.gen()
        assert at(guard) != at(zero)
        forms = [R([at(a) for a in row]) for row in e]
        nonzero = [f for f in forms if not f.is_zero()]
        if not nonzero:
            vertical += d
            out("OPEN-vertical",d,pack(h).hex())
            continue
        G = nonzero[0].monic()
        for f in nonzero[1:]:
            G = G.gcd(f)
        assert 0 <= G.degree() <= 2 and G.is_monic()
        G = quo(G,G.gcd(G.derivative()))
        assert G.is_monic() and G.gcd(G.derivative()).is_one()
        assert all((f%G).is_zero() for f in forms)
        if G.degree():
            pairs += d*G.degree()
            out("OPEN-factor",d,G.degree(),pack(h).hex(),
                b"".join(wire(a) for a in G.coeffs()).hex())
    assert pairs <= 2*MAX_PROJ and vertical <= MAX_PROJ
    out("checked scale factors/geometric scales/geometric pairs/vertical scales",
        len(factors),rad.degree(),pairs,vertical)
    if pairs or vertical:
        out("OPEN necessary midpoint-line support only; no actual lift")
    else:
        out("EMPTY all guarded affine midpoint-line syzygy residues")

if __name__ == "__main__":
    main()
