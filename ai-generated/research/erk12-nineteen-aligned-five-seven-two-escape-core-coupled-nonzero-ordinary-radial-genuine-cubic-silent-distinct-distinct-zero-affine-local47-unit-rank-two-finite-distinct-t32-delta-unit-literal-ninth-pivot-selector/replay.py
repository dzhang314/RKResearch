"""Held fixed T=32: literal ninth-pivot projection and original inverse/reverse."""
from ast import literal_eval
from hashlib import sha256
from pathlib import Path
import os
import resource
import signal
import sys

P = 47
D = (21,3,29,45,21,1)
LEDGER = "96f46b18a7543b1a0f7b12c96cb532f03f1619ea29844a2f45aa6688ff3ae0e3"
PINS = [
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-delta-unit-ninth-pivot-quotient-plan",
        "484afbb102c1704b0deab86ac6b7eeb72631663a23c43cae4907f0b1d9dc937f"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-q0-delta-unit-two-cubic-selector",
        "678905852257a620eb9dc96733b68d626aec2f2390a464377a96c6919c4905e8"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-delta-drop-remaining-scale-union-selector",
        "285974bac023250e2a114f40f1cd5afd97097f1ca8f8558c6f457c608c41f207"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-delta-drop-degree-1642-quotient-selector",
        "fdcd07bb4b0f41564537e6a0b77f3a3e16dfcc1654c119c666906bef39f7310f"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-delta-drop-high-minor-remainder-selector",
        "8c2d0f9fa7fa17c3a7c81bf7bd853139abc8c9042145225394601998100dc5d8"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-global-inverse-cubic-syzygy",
        "40ad82bb5eb8720204f2fd9c352a9a0bc792f090b8f674f1ddf885dad3effaf7"
    ]
]
FILES = {
    "tri": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-guarded-rank-zero-triangular-preprocessing/receipt.txt",
        "c6e36f2517137b9b4a8c2475cae232faeea52dbea825667146a67fe3de6ed90e"
    ],
    "union": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-delta-drop-remaining-scale-union-selector/receipt.txt",
        "5c762ec200ba78a097c2abf46896333f121da5740e7e32d87e35bd961884f982"
    ],
    "quo": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-delta-drop-high-minor-remainder-selector/receipt.txt",
        "eb8ff93cd37c5cd380653418600be15c2b00c8a126e1d75b6a2aa519187b9774"
    ],
    "setup": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-delta-drop-degree-1642-quotient-selector/replay.py",
        "ed66b014fa115254a0936be7312778dbdad2841d4280e0e944b0ea4aba98bd1a"
    ],
    "inverse": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-q0-delta-unit-two-cubic-selector/replay.py",
        "b00bbca1f68df5b243788e579452bf1c5c75708ad6d4d6738dbc1a218da61fed"
    ]
}
incoming = 0
_KEEP = []

def cap(kind,limit):
    _,hard = resource.getrlimit(kind)
    if hard != resource.RLIM_INFINITY:
        limit = min(hard,limit)
    resource.setrlimit(kind,(limit,limit))

def timeout(_sig,_frame):
    raise SystemExit("OPEN arithmetic time cap")

def checked(path,digest):
    global incoming
    with path.open("rb") as src:
        out = src.read(512*1024-incoming+1)
    incoming += len(out)
    assert incoming <= 512*1024 and sha256(out).hexdigest() == digest,path
    return out

def section(src,lo,hi):
    assert src.count(lo)==src.count(hi)==1
    tail = src.split(lo,1)[1]
    assert hi in tail
    return lo+tail.split(hi,1)[0]

def shared(data,tr,quo):
    env = dict(globals())
    coeff = section(data["setup"],"    from flint import fmpz_mod_poly_ctx\n",
                    "    q0 = C([10,16,28,7,1])\n")
    exec(compile("def setup(tr,quo_receipt):\n"+coeff+
                 "    return C,z,o,T,Delta,U,V,W,wire,exact\n",
                 "verified-common-triples-setup","exec"),env)
    algebra = section(data["inverse"],"def trim(a):\n","def check_irred(f,x,o):\n")
    exec(compile(algebra,"verified-padded-cubic-algebra","exec"),env)

    # Reuse the witnessed original inverse/reverse equations. The q0-specific
    # r=0 guard must NOT transfer to T=32; keep r only as a reported coordinate.
    tail = section(data["inverse"],"    S = sub(mul(beta,HH.invh(alpha,g)),ci(D[4]))\n",
                   "\ndef main():\n")
    guard = "    assert all(HH.gcd(g,red(x)) == one for x in (rho,y,sub(rho,y),r))\n"
    assert tail.count(guard) == 1
    tail = tail.replace(guard,guard.replace("sub(rho,y),r","sub(rho,y)"))
    prologue = (
        "def reverse_on_fibre(HH,g,b,m,aux,r,show):\n"
        "    k,a,CC,alpha,beta = aux\n"
        "    one = HH.int(1)\n"
        "    assert g != one and HH.gcd(g,alpha) == one\n"
        "    def red(x): return HH.rem(x,g)\n"
        "    def add(x,y): return red(HH.add(x,y))\n"
        "    def sub(x,y): return red(HH.sub(x,y))\n"
        "    def mul(x,y): return red(HH.mul(x,y))\n"
        "    def sm(x,n): return red(HH.scale(x,HH.o*n))\n"
        "    def ci(n): return HH.int(n)\n\n"
    )
    exec(compile(prologue+tail,"verified-original-ordered-reverse-no-q0-r-guard","exec"),env)
    return env["setup"](tr,quo),env

def raw_cubics(HH,delta,U,V):
    d0,d1,d2,d3,d4,_ = D
    add,sub,mul = HH.add,HH.sub,HH.mul
    sc = lambda a,k: HH.scale(a,HH.o*k)
    x = HH.h
    a = sub(x,HH.int(d4))
    de = HH.const(delta)
    P0,J1,P2 = (HH.add(HH.const(v),HH.scale(x,u)) for u,v in zip(U,V,strict=True))
    K0 = add(P0,sc(de,d1))
    CN = sub(mul(add(HH.int(d3),sc(a,d4)),de),P2)
    A = add(mul(de,mul(a,a)),CN)
    B = add(sub(mul(P2,a),J1),sc(de,d2))
    Gamma = sub(mul(J1,a),P0)
    f2low = add(add(sc(P2,d3),sc(J1,d4)),sub(P0,sc(mul(x,de),d2)))
    F2 = add(mul(de,mul(B,B)),mul(A,sub(mul(de,f2low),mul(P2,P2))))
    Q = add(sub(mul(P2,K0),mul(J1,J1)),mul(de,sub(sc(J1,d2),sc(P2,d1))))
    J3 = sub(add(mul(de,mul(Gamma,Gamma)),mul(A,Q)),mul(mul(de,B),add(sc(de,d0),mul(a,K0))))
    assert all(len(f)<=4 and all(c.degree()<=6 for c in f) for f in (F2,J3))
    return F2,J3

def pad(f,z):
    assert len(f)<=4
    return f+(z,)*(4-len(f))

def fibre(env,C,K,J,order,delta,U,V,raw,wire):
    E = env["H"](C,K,J)
    exact_inverse = env["inverse_cubics"]
    invdelta = E.invbase(delta)
    b = E.h
    m = tuple(E.scale(E.add(E.const(v),E.scale(b,u)),invdelta) for u,v in zip(U,V,strict=True))
    for w,u,v in zip(m,U,V,strict=True):
        assert E.scale(w,delta) == E.add(E.const(v),E.scale(b,u))
    (f2,f1,j3),aux = exact_inverse(E,b,m)
    assert tuple(E.scale(q,delta**3) for q in (f2,j3)) == tuple(E.reduct(q) for q in raw)
    print("fixed r factor",J.degree(),wire(J),"R multiplicity",order,
          "actual b degrees F2,F1,J3",tuple(len(f)-1 for f in (f2,f1,j3)),flush=True)
    alpha = aux[3]
    one = E.int(1)
    assert len(alpha)==3 and alpha[-1]==E.o
    if not f2 and not f1:
        assert not j3
        print("EMPTY identically zero inverse pencil by separable unit-plane obstruction",flush=True)
        return 0

    common = E.gcd(E.gcd(f2,f1),j3)
    assert common and len(common)<=4
    square = E.exact(common,E.gcd(common,E.derivative(common)))
    assert E.gcd(square,E.derivative(square))==one and len(square)-1 <= order
    removed = E.gcd(square,alpha)
    g = E.exact(square,removed)
    print("true inverse common, squarefree, noninvertible alpha, paid degrees",
          tuple(len(x)-1 for x in (common,square,removed,g)),flush=True)
    if g == one:
        return 0
    r = E.const(C([0,1]))
    return env["reverse_on_fibre"](E,g,b,m,aux,r,wire)

def main():
    assert __debug__ and len(sys.argv)<=2
    cap(resource.RLIMIT_AS,1024**3)
    cap(resource.RLIMIT_CPU,8)
    cap(resource.RLIMIT_FSIZE,16*1024)
    signal.signal(signal.SIGALRM,timeout)
    signal.setitimer(signal.ITIMER_REAL,10)
    root = Path(sys.argv[1]) if len(sys.argv)==2 else Path(__file__).resolve().parent.parent
    for slug,digest in PINS:
        folder = root/slug
        for line in checked(folder/"SHA256SUMS",digest).decode("ascii").splitlines():
            h,n = line.split("  ",1)
            assert Path(n).name == n
            checked(folder/n,h)
    data = {k:checked(root/n,h).decode("ascii") for k,(n,h) in FILES.items()}
    tri,quo,union = (data[k].splitlines() for k in ("tri","quo","union"))
    assert tri[-1] == "READY guarded triangular preprocessing only "+LEDGER
    rec = [s for s in tri if s.startswith(("BASE ","TRIPLES ","TRI "))]
    assert len(rec)==7 and sha256("".join(s+"\n" for s in rec).encode("ascii")).hexdigest()==LEDGER
    assert len(rec[-1].split())==5 and rec[-1].split()[:4]==["TRI","1","5","0f01"]
    assert "fixed coverage block TRI5 1 (0, 0, 0, 0, 0) 1 1 0f01" in union
    tag,x = rec[1].split()
    tr = bytes.fromhex(x)
    assert tag=="TRIPLES" and len(tr)==324 and all(x<P for x in tr)
    (C,z,o,T,Delta,U,V,W,wire,exact),env = shared(data,tr,quo)
    from flint import fmpz_mod_ctx
    K = fmpz_mod_ctx(P)
    _KEEP.extend((K,))
    assert K(1) == o[0]
    HH = env["H"](C,K)
    assert D == tuple((x*pow(132,-1,P))%P for x in (-1,20,-120,300,-330,132))
    def evalD(x):
        ans = z
        for t in reversed(D):
            ans = ans*x+t
        return ans
    assert (evalD(T)+evalD(o-T)).is_zero()
    bezout = env["bezout"]
    rexact = env["pexact"]

    def ev(f):
        u = 0
        for c in reversed(f):
            u = (32*u+int(c))%P
        return u
    def specialize(row):
        return C([ev(c) for c in row])
    delta = specialize(Delta)
    U,V = tuple(map(specialize,U)),tuple(map(specialize,V))
    assert delta.degree()==2 and int(delta[2])!=0
    assert all(p.degree()<=2 for p in (*U,*V))
    for i in (1,2):
        assert delta*specialize(W[i]) == U[0]*V[i]-U[i]*V[0]
    phase = C([15,1])
    assert phase == T-32 and ev(phase)==0

    raw = raw_cubics(HH,delta,U,V)
    Rraw = bezout(*(pad(f,z) for f in raw))
    assert Rraw.degree()<=36
    power = delta**9
    assert power.degree()==18
    R = exact(Rraw,power)
    assert R.degree()<=18 and R*power == Rraw
    print("T=32 only; true Delta",wire(delta),"raw actual b degrees",tuple(len(f)-1 for f in raw),
          "raw/divided r degrees",Rraw.degree(),R.degree(),"raw",wire(Rraw),"R",wire(R),flush=True)

    # The direct literal quotient is the proof path even if either norm fails.
    ds = delta*(K(1)/delta[2])
    assert ds.is_monic() and ds*delta[2]==delta
    def c(f,i):
        return f[i] if i<=f.degree() else K(0)
    def norm(f):
        f = f%ds
        a,h = c(f,0),c(f,1)
        return a*a-ds[1]*a*h+ds[0]*h*h
    n0,n2 = norm(U[0]),norm(U[2])
    print("coefficient norms U0,U2",int(n0),int(n2),flush=True)
    if n0!=K(0) and n2!=K(0):
        E = env["H"](C,K,ds)
        b0 = ((-V[0])*E.invbase(U[0]))%ds
        c0 = tuple(rexact(u*b0+v,delta) for u,v in zip(U,V,strict=True))
        assert b0.degree()<=1 and all(w.degree()<=1 for w in c0)
        bc = env["trim"]((b0,delta))
        mc = tuple(env["trim"]((w,u)) for w,u in zip(c0,U,strict=True))
        (f2,_,j3),_ = env["inverse_cubics"](HH,bc,mc)
        Q = bezout(pad(f2,z),pad(j3,z))
        assert Q==R
        print("independent compensated coefficient comparison MATCH",
              tuple(len(g)-1 for g in (f2,j3)),flush=True)
    else:
        print("coefficient-norm exception: compensation skipped; literal quotient retained",flush=True)
    if R.is_zero():
        print("OPEN T=32 identically zero divided r projection",flush=True)
        return

    square = exact(R,R.gcd(R.derivative()))
    square = square*(K(1)/square[square.degree()])
    assert square.is_monic() and square.gcd(square.derivative()).is_one()
    physical = exact(square,square.gcd(delta))
    assert physical.is_monic() and physical.gcd(delta).is_one()
    print("squarefree r degree",square.degree(),"paid r degree",physical.degree(),
          "removed Delta factor",wire(exact(square,physical)),flush=True)
    if physical.is_one():
        print("EMPTY fixed T=32 Delta-unit orbit by literal necessary support",flush=True)
        return

    lc,factors = physical.factor()
    assert int(lc)==1 and len(factors)<=18
    factors = sorted(factors,key=lambda x:(x[0].degree(),wire(x[0])))
    _KEEP.extend((physical,factors))
    back = o
    for J,e in factors:
        assert int(e)==1 and J.is_monic() and J.is_irreducible()
        assert J.gcd(back).is_one() and J.gcd(delta).is_one()
        back = back*J
    assert back==physical and sum(J.degree() for J,_ in factors)==physical.degree()

    surviving = 0
    for J,_ in factors:
        order,rem = 0,R
        while (rem%J).is_zero():
            rem = exact(rem,J)
            order += 1
            assert order*J.degree()<=18
        assert order and not rem.is_zero()
        surviving += J.degree()*fibre(env,C,K,J,order,delta,U,V,raw,wire)
    assert 0<=surviving<=18
    print("fixed T=32 necessary geometric r/b survivors",surviving,flush=True)
    if surviving:
        print("OPEN fixed T=32 residue support only; no real tableau lift",flush=True)
    else:
        print("EMPTY paid T=32 Delta-unit by original inverse/ordered reverse",flush=True)

if __name__ == "__main__":
    main()
    sys.stdout.flush()
    sys.stderr.flush()
    os._exit(0)
