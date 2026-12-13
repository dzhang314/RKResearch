"""Held one already-paid T32 coefficient comparison, no fibre or reverse rerun."""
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
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-t32-delta-unit-literal-ninth-pivot-selector",
        "3a17c965d7abead7f30e0b6a56c0b762108d33f5a1f5af8d5f164dd5a2fda4d4"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-global-inverse-cubic-syzygy",
        "40ad82bb5eb8720204f2fd9c352a9a0bc792f090b8f674f1ddf885dad3effaf7"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-q0-delta-unit-two-cubic-selector",
        "678905852257a620eb9dc96733b68d626aec2f2390a464377a96c6919c4905e8"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-delta-drop-degree-1642-quotient-selector",
        "fdcd07bb4b0f41564537e6a0b77f3a3e16dfcc1654c119c666906bef39f7310f"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-delta-drop-high-minor-remainder-selector",
        "8c2d0f9fa7fa17c3a7c81bf7bd853139abc8c9042145225394601998100dc5d8"
    ]
]
FILES = {
    "tri": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-guarded-rank-zero-triangular-preprocessing/receipt.txt",
        "c6e36f2517137b9b4a8c2475cae232faeea52dbea825667146a67fe3de6ed90e"
    ],
    "t32": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-t32-delta-unit-literal-ninth-pivot-selector/replay.py",
        "23de389ed6f8a171c7ee6d348b7272cb913596cbbd60d00f8894e09957a33dcf"
    ],
    "old": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-t32-delta-unit-literal-ninth-pivot-selector/receipt.txt",
        "3f6d0388029e43a335deb51ce6f4c13945e7cc00b75b66049d2e12853131879f"
    ],
    "inverse": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-q0-delta-unit-two-cubic-selector/replay.py",
        "b00bbca1f68df5b243788e579452bf1c5c75708ad6d4d6738dbc1a218da61fed"
    ],
    "setup": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-delta-drop-degree-1642-quotient-selector/replay.py",
        "ed66b014fa115254a0936be7312778dbdad2841d4280e0e944b0ea4aba98bd1a"
    ],
    "quo": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-delta-drop-high-minor-remainder-selector/receipt.txt",
        "eb8ff93cd37c5cd380653418600be15c2b00c8a126e1d75b6a2aa519187b9774"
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
    raise SystemExit("OPEN held T32 coefficient time cap")

def checked(path,digest):
    global incoming
    with path.open("rb") as src:
        out = src.read(512*1024-incoming+1)
    incoming += len(out)
    assert incoming <= 512*1024 and sha256(out).hexdigest() == digest,path
    return out

def kernels(src):
    lo,hi = "def section(src,lo,hi):\n","def fibre(env,C,K,J,order,delta,U,V,raw,wire):\n"
    assert src.count(lo)==src.count(hi)==1
    tail = src.split(lo,1)[1]
    assert hi in tail
    env = dict(globals())
    exec(compile(lo+tail.split(hi,1)[0],"verified-t32-coefficient-helpers-only","exec"),env)
    return env["shared"],env["raw_cubics"],env["pad"]

def quadratic_resultant(f,g):
    assert len(f)==len(g)==3
    c10 = f[1]*g[0]-g[1]*f[0]
    c20 = f[2]*g[0]-g[2]*f[0]
    c21 = f[2]*g[1]-g[2]*f[1]
    return -(c10*c21-c20*c20)

def second_leg(HH,delta,U,V):
    d0,d1,d2,d3,d4,_ = D
    add,sub,mul = HH.add,HH.sub,HH.mul
    sc = lambda f,k: HH.scale(f,HH.o*k)
    x = HH.h
    a = sub(x,HH.int(d4))
    de = HH.const(delta)
    P0,J1,P2 = (add(HH.const(v),HH.scale(x,u)) for u,v in zip(U,V,strict=True))
    CN = sub(mul(add(HH.int(d3),sc(a,d4)),de),P2)
    alpha = add(mul(de,mul(a,a)),CN)
    beta = add(sub(mul(P2,a),J1),sc(de,d2))
    gamma = sub(mul(J1,a),P0)
    psi = sub(mul(de,add(add(sc(P2,d3),sc(J1,d4)),sub(P0,sc(mul(x,de),d2)))),mul(P2,P2))
    chi = sub(sub(mul(J1,CN),mul(mul(de,de),add(HH.int(d0),sc(a,d1)))),
              sc(mul(de,gamma),d4))
    F1 = add(mul(de,mul(gamma,beta)),mul(alpha,chi))
    assert len(F1)<=4 and all(c.degree()<=6 for c in F1)
    assert all(len(f)<=3 for f in (alpha,beta,psi))
    assert all(c.degree()<=2 for f in (alpha,beta) for c in f)
    assert all(c.degree()<=4 for c in psi)
    return F1,alpha,beta,psi

def main():
    assert __debug__ and len(sys.argv)<=2
    cap(resource.RLIMIT_AS,1024**3)
    cap(resource.RLIMIT_CPU,4)
    cap(resource.RLIMIT_FSIZE,12*1024)
    signal.signal(signal.SIGALRM,timeout)
    signal.setitimer(signal.ITIMER_REAL,6)
    root = Path(sys.argv[1]) if len(sys.argv)==2 else Path(__file__).resolve().parent.parent
    for sl,digest in PINS:
        folder = root/sl
        for ln in checked(folder/"SHA256SUMS",digest).decode("ascii").splitlines():
            h,n = ln.split("  ",1)
            assert Path(n).name==n
            checked(folder/n,h)
    data = {k:checked(root/n,h).decode("ascii") for k,(n,h) in FILES.items()}
    tri,quo,old = (data[k].splitlines() for k in ("tri","quo","old"))
    assert tri[-1]=="READY guarded triangular preprocessing only "+LEDGER
    rec = [s for s in tri if s.startswith(("BASE ","TRIPLES ","TRI "))]
    assert len(rec)==7 and sha256("".join(s+"\n" for s in rec).encode("ascii")).hexdigest()==LEDGER
    tag,rr = rec[1].split()
    tr = bytes.fromhex(rr)
    assert tag=="TRIPLES" and len(tr)==324 and all(t<P for t in tr)
    assert rec[-1].split()[:4]==["TRI","1","5","0f01"]
    assert old[-1]=="EMPTY paid T=32 Delta-unit by original inverse/ordered reverse"
    assert old[1]=="coefficient norms U0,U2 44 29"
    assert old[2]=="independent compensated coefficient comparison MATCH (3, 3)"
    assert old[3]=="squarefree r degree 18 paid r degree 18 removed Delta factor 01"
    assert old[0].split()[0]=="T=32" and old[0].split()[-2]=="R"
    assert old[0].split()[-1]=="0f0b152b260e0907122a1b120c27042d0f1c1d"
    archived = [s.split() for s in old if s.startswith("fixed r factor ")]
    assert len(archived)==5
    lost,kept = [],[]
    j=0
    for i,s in enumerate(old):
        if not s.startswith("fixed r factor "):
            continue
        ar = archived[j]
        assert ar[5:8]==["R","multiplicity","1"]
        val = old[i+1]
        if val.endswith("(0, 0, 0, 0)"):
            assert ar[3]=="3" and s.endswith("(3, 3, 3)")
            lost.append(ar[4])
        else:
            assert val.endswith("(1, 1, 0, 1)")
            kept.append(ar[4])
        j+=1
    assert j==5 and tuple(lost)==("042a1e01","222d1c01") and tuple(kept)==(
        "0201","1301","14170905050611111f0301")

    shared,rawfun,pad = kernels(data["t32"])
    (C,z,o,T,Delta,U,V,W,wire,exact),alg = shared(data,tr,quo)
    from flint import fmpz_mod_ctx
    K = fmpz_mod_ctx(P)
    _KEEP.append(K)
    H = alg["H"](C,K)
    def rawpoly(s): return C(list(bytes.fromhex(s)))
    R23 = rawpoly(old[0].split()[-1])
    def ev(p):
        v = 0
        for x in reversed(p):
            v = (32*v+int(x))%P
        return v
    def at(q): return C([ev(p) for p in q])
    delta,U,V = at(Delta),tuple(map(at,U)),tuple(map(at,V))
    assert delta.degree()==2 and wire(delta)=="261321" and R23.degree()==18
    assert all(delta*at(W[i])==U[0]*V[i]-U[i]*V[0] for i in (1,2))
    assert R23.gcd(delta)==o and R23.gcd(R23.derivative())==o
    F2,_ = rawfun(H,delta,U,V)
    F1,alpha,beta,psi = second_leg(H,delta,U,V)
    assert len(alpha)==len(beta)==len(psi)==3
    assert alpha[2]==delta and beta[2]==U[2] and psi[2]==-(U[2]**2)
    assert not U[2].is_zero()

    # The two-by-two Bezout top-column specialization is before any U2 inversion.
    c10 = psi[1]*beta[0]-beta[1]*psi[0]
    c20 = psi[2]*beta[0]-beta[2]*psi[0]
    d20 = -U[2]*beta[0]-psi[0]
    d21 = -U[2]*beta[1]-psi[1]
    preE = -(c10*d21-c20*d20)
    assert preE.degree()<=10 and preE*U[2]==quadratic_resultant(psi,beta)
    E = exact(preE,delta**2)
    A = exact(quadratic_resultant(alpha,beta),delta)
    assert E.degree()==6 and A.degree()<=6
    R21 = exact(alg["bezout"](pad(F2,z),pad(F1,z)),delta**9)
    assert R21.degree()<=18 and R23*A==R21*E
    Q = exact(R23,E)
    assert Q.degree()==12
    if A.is_zero():
        print("OPEN independent A division: identically zero A, identity checked",flush=True)
    else:
        assert Q==exact(R21,A)
    bad = rawpoly(lost[0])*rawpoly(lost[1])
    good = rawpoly(kept[0])*rawpoly(kept[1])*rawpoly(kept[2])
    assert E==bad*E[E.degree()] and Q==good*Q[Q.degree()] and bad.gcd(good)==o
    print("T32 coefficient-only E,A degrees",E.degree(),A.degree(),"wires",wire(E),wire(A),flush=True)
    print("T32 R21,Q degrees",R21.degree(),Q.degree(),"wires",wire(R21),wire(Q),flush=True)
    print("exact resultant cross identity, archived 6 lost and 12 genuine-projection supports MATCH",flush=True)

if __name__ == "__main__":
    main()
    sys.stdout.flush()
    sys.stderr.flush()
    os._exit(0)
