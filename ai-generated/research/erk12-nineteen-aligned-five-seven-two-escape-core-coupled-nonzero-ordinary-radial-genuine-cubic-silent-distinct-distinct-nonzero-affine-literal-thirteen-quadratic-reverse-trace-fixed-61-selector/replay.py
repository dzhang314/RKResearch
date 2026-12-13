"""One prime-61 exact trace fixture; no search or full prior replay."""
import ast
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import resource
import sys

PINS = {
    "proof": (
        ("erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-nonzero-affine-literal-thirteen-quadratic-reverse-trace/SHA256SUMS", "05095047d0f0e84f85a37522fe70f3cfbf72eed953de1649194ecfba251d40c6"),
        ("erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-nonzero-affine-literal-thirteen-quadratic-reverse-trace/README.md", "fb3b86841979355402da679011ac0f8b61ce348f504316abb0dc1e00656a5fb5"),
    ),
    "old": (
        ("erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-reverse-fibre-61-60-exit/SHA256SUMS", "6fb1ae5a0190168d4166fddb8de4eb318c7876acc5c824e536a5f6b971b4d362"),
        ("erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-reverse-fibre-61-60-exit/replay.py", "14e29a590642cd858f92e1019c078cd6251e96e06a3346f59973ed1f18cd5a2c"),
        ("erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-reverse-fibre-61-60-exit/replay.expected.txt", "fb45628a2ee75f9418fce8b067a9a14dd9dc1a5435bdbcde7a3f305ec30172bf"),
    ),
    "gen": (
        ("erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-generic-finite-scales/SHA256SUMS", "7452359a978a0ffa796766fa828603f42c67e7065e08f25fd7b9268b2109e5d9"),
        ("erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-generic-finite-scales/replay.py", "60832ed403fee3b42f985bf6d50b88ed2a128916cf5ec74596a08aeb426ea9c3"),
    ),
    "chart": (
        ("erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-symmetric-regular-f-projection/SHA256SUMS", "119adf2f561c9b4b84dd8f04d3d5bcd20b064dcd337bbe7a98138b16cc4a22e2"),
        ("erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-symmetric-regular-f-projection/replay.py", "6be3890b982ef39813c6f85e7f6ba8f46c616016dcca4d04a91f224262ed4791"),
    ),
    "pair": (
        ("erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-unordered-root-pair-projection/SHA256SUMS", "42204309c8cc440c22e11d2ef96870bf5d87c4316f12f905987295569dba07c0"),
        ("erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-unordered-root-pair-projection/replay.py", "637663569187e16710d8a782bccb34d9bcc57071f17375bee30ff7cb668148c7"),
    ),
    "match": (
        ("erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-nonzero-affine-prefix-match/SHA256SUMS", "06f4aa020f6f0ddc676a5d924d39ed893fe79905b8af43d3d3d0162d8aae7399"),
        ("erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-nonzero-affine-prefix-match/replay.py", "3229768ea72ade5d1e7f24861bda57ec5cf0f1cab0713f13845eb112c87957ea"),
    ),
}

class Open(Exception):
    pass

def need(test, reason):
    if not test:
        raise Open(reason)

def cap():
    resource.setrlimit(resource.RLIMIT_CPU, (14, 16))
    resource.setrlimit(resource.RLIMIT_AS, (768 * 1024**2, 768 * 1024**2))

def load_pins():
    folder = Path(__file__).resolve().parent.parent
    result = {}
    for key, rec in PINS.items():
        result[key] = {}
        for rel, digest in rec:
            data = (folder / rel).read_bytes()
            assert sha256(data).hexdigest() == digest
            result[key][Path(rel).name] = data.decode("utf-8")
    return result

def cut(text, boundary):
    assert text.count(boundary) == 1
    return text.split(boundary, 1)[0]

def exact_tenth(text):
    src = cut(text, "\nG=sqs[0].n.gcd(sqs[1].n)\n")
    a = "t0,r0=C.gens()"
    b = "  n,d=PF(n),PF(d)\n  assert d!=0"
    assert src.count(a) == src.count(b) == 1
    src = src.replace(a, "t0,r0=C.constant(60),C.constant(33)", 1)
    src = src.replace(b, b + "\n  assert tuple(d.degrees()) == (0,0)\n"
                      "  need(int(d.leading_coefficient()) % 61 != 0, "
                      "'original tenth denominator not a 61-unit')", 1)
    fixed = {"need": need}
    try:
        exec(compile(src, "constant restriction of pinned tenth formulas", "exec"), fixed)
    except (AssertionError, ZeroDivisionError) as err:
        raise Open("pinned tenth formula or exact division failed at the fixed field") from err
    return fixed

def funcs(source, env, names):
    defs = {node.name: node for node in ast.parse(source).body
            if isinstance(node, ast.FunctionDef) and node.name in names}
    assert set(defs) == set(names)
    for name in names:
        text = ast.get_source_segment(source, defs[name])
        assert text is not None
        exec(compile(text, f"authenticated function {name}", "exec"), env)

def wire(elt):
    return [int(elt.get((i,), elt.ring.domain.zero)) for i in range(elt.degree() + 1)]

def d5(y):
    return 132*y**5 - 330*y**4 + 300*y**3 - 120*y**2 + 20*y - 1

def compose(f, g):
    out = g.ring.zero
    for i in range(f.degree(), -1, -1):
        out = out*g + f.get((i,), f.ring.domain.zero)
    return out

def main():
    cap()
    inputs = load_pins()
    f = exact_tenth(inputs["gen"]["replay.py"])
    env = {"combinations": combinations}
    header = cut(inputs["chart"]["replay.py"], "\nfrom pathlib import Path")
    exec(compile(header, "authenticated normalized Chart prefix", "exec"), env)
    funcs(inputs["pair"]["replay.py"], env, ("cols", "profile_polynomials", "pair_coeff"))
    funcs(inputs["match"]["replay.py"], env, ("inverse", "independent", "minors_of_clock"))
    K = env["GF"](61)

    def cv(z):
        def cf(a):
            return int(a.leading_coefficient()) if a else 0
        d = K(cf(z.d))
        need(d != K.zero, "output rational denominator not a unit")
        return K(cf(z.n))/d

    need(all(cv(z) == K.zero for z in f["sqs"]), "literal tenth norm mismatched old receipt")
    aff = f["sqrs"][0]
    need(aff.degree() <= 1, "literal tenth remainder bad degree")
    j0, j1 = cv(aff[0]), cv(aff[1])
    need(j1 != K.zero, "literal affine tenth leader nonunit")
    xt = -j0/j1
    need(cv(f["B10"](f["RF"](int(xt)))) == K.zero, "derived tenth not on literal quadratic")
    try:
        chart = env["Chart"](K, K(60), K(33), xt)
    except (AssertionError, ZeroDivisionError) as err:
        raise Open("fixed original Chart old frame or true head recovery not paid") from err
    x, R = chart.x, chart.R
    def local(z):
        return R.from_dict({(i,): cv(z[i]) for i in range(z.degree() + 1)})
    assert (chart.P, chart.m, chart.Q, chart.T, chart.Rr, chart.qq) == tuple(
        local(f[name]) for name in ("P", "m", "Q", "T", "rr", "qq"))
    H, I, P = chart.H11, chart.D11, chart.P
    Theta = (x-1/chart.t)*chart.phi(x)
    gcd, inverse = env["pgcd"], env["inverse"]
    need(H.degree() == 5 and I.degree() == 2 and gcd(H, I).degree() == 0,
         "first-eight true H/I degrees or coprimality unpaid")
    need(P.degree() == 5 and gcd(P, (x-2)*Theta*P.diff(x)).degree() == 0,
         "filled marker, simple roots or exact marker inverse unpaid")
    need(gcd(chart.old11, chart.old11.diff(x)*(x-2)).degree() == 0,
         "old singleton/filled separation unpaid")
    try:
        cs = env["pair_coeff"](chart)
    except (AssertionError, ZeroDivisionError) as err:
        raise Open("fixed pure partner line not paid") from err
    need(len(cs) == 2 and cs[0] == (K(2), K(16), K.zero), "archived pair line mismatch")
    ss, pp, xi = K(38), K(39), K(60)
    pairA, pairB = x*x-ss*x, R.one
    pair = pairA + pp*pairB
    need(all(u+v*ss+w*pp == K.zero for u,v,w in cs), "one true partner line fails")
    need(chart.U % pair == 0 and
         gcd(pair, pair.diff(x)*(x-2)*chart.old11*I).degree() == 0, "literal Q2 guards unpaid")
    need(P(xi) != K.zero and ((x-2)*chart.old11*pair)(xi) != K.zero, "literal match unit/old guard")
    Z = Theta*inverse(x-2,P) % P
    invH = inverse(H,I)
    def reduced_old(q):
        Pi = chart.old11*q
        B = Pi*invH % I
        C = chart.quo(Pi-H*B,I)
        assert H*B+I*C == Pi and C.degree() <= 6
        return B,C
    b0,c0 = reduced_old(pairA)
    b1,c1 = reduced_old(pairB)
    _, indexes, M, match_gcd = env["minors_of_clock"](P,Z,[c0,c1,-H,-x*H],K)
    need(indexes == [0,1,2,3], f"actual match span rank {len(indexes)}, not four")
    need(match_gcd(xi) == K.zero, "archived root does not satisfy rank-four match")
    vals = [[z(xi) for z in row] for row in M]
    sol = None
    for J in combinations(range(5), 4):
        sol = env["solve"]([vals[j][:-1] for j in J], [vals[j][-1] for j in J], K.one)
        if sol is not None:
            break
    exp = [K(59),K(59)*pp,K(5),K(57)]
    need(sol == exp and all(env["dot"](row[:-1],sol) == row[-1] for row in vals),
         "archived normalized match coordinates not recovered")
    lam,_,k0,k1 = sol
    A = lam*(b0+pp*b1)+I*(k0+k1*x)
    C = lam*(c0+pp*c1)-H*(k0+k1*x)
    Pi = chart.old11*pair
    assert H*A+I*C == lam*Pi
    assert ((x-2)*(x-xi)*C-Theta) % P == 0
    S, q = chart.Rr-chart.qq*chart.m,chart.qq
    N = A*A*q*P-A*C*S-C*C
    assert N == -chart.square(-C,A)
    need(N.degree() == 12, "true reduced hull leader not paid")
    nu = N[12,]
    tail = chart.quo(N,nu*Pi)
    need(tail == x**4+10*x**3+24*x*x+56*x+16, "archived hull not recovered")
    need(gcd(tail,tail.diff(x)*Pi*(x-2)*(x-xi)*P*A*C).degree() == 0,
         "independent fixture tail CRT guards unpaid")
    print("fixed input 61/60/33, literal tenth", int(xt), "rank", len(indexes),
          "matched solution", list(map(int,sol)), "H", wire(H), "Theta", wire(Theta))

    from sympy.polys.domains import QQ
    _, Yq = env["ring"]("Yq", QQ)
    Dq = d5(Yq)/132
    assert d5(1-Yq) == -d5(Yq)
    pure = [(Yq**i % Dq).get((4,),QQ.zero) for i in (5,6)]
    assert pure == [QQ(5)/2, QQ(175)/44]
    Y,y = env["ring"]("y", K)
    D = d5(y)/132
    Xy = (1-y)/chart.t
    assert compose(P,Xy).monic() == D and gcd(compose(Theta,Xy),D).degree() == 0
    S0 = (y**3*compose(H,Xy)*(Xy-2)*inverse(compose(Theta,Xy),D)) % D
    v = [S0.get((i,),K.zero) for i in range(5)]
    e = [(S0*y*y/20 % D).get((4,),K.zero),
         (-S0*y/8 % D).get((4,),K.zero), (S0/12 % D).get((4,),K.zero)]
    assert e == [(v[2]+K(5)*v[3]/2+K(175)*v[4]/44)/20,
                 -(v[3]+K(5)*v[4]/2)/8,v[4]/12]
    yy = 1-chart.t*x
    rho = yy(xi)
    assert rho == K.zero and P(xi) == K.one
    J0 = yy**4/20
    G0 = chart.quo(yy*J0,x-xi)
    V = -C*inverse(A,tail)%tail
    Ktail = -q*A*inverse(C,tail)%tail
    assert (P*Ktail-(V-S)) % tail == 0 and (V*Ktail-q) % tail == 0
    gamma = (Ktail*G0 % tail).get((3,),K.zero)
    marker = (H*(x-2)*yy*J0*inverse(Theta,P)%P).get((4,),K.zero)/P[5,]
    assert marker == (-chart.t)**4*e[0]/P[5,]
    assert lam*gamma/nu + marker == K.zero
    print("exact y5/y6", *map(str,pure), "S0", list(map(int,v)), "quadratic", list(map(int,e)))
    print("fixed rho",int(rho),"gamma",int(gamma),"marker trace",int(marker),
          "normalized direct and residue-transfer values agree")
    print("MATCH-TRACE-NONZERO at this residue only" if marker != K.zero else
          "MATCH-TRACE-ZERO; this fixture proves no nonidentity")

if __name__ == "__main__":
    if len(sys.argv) != 1:
        raise SystemExit("one fixed record; no arguments")
    try:
        main()
    except Open as exc:
        print("OPEN:", exc)
