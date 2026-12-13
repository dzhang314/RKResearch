"""Held one residual field per process: T24 low rank or T9 Delta-unit."""
from ast import literal_eval
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import os
import resource
import signal
import sys

P = 47
D = (21,3,29,45,21,1)
LEDGER = "96f46b18a7543b1a0f7b12c96cb532f03f1619ea29844a2f45aa6688ff3ae0e3"
BIG_PRE = "3143266d4a6253dde9d384409dc9032e488e834cdf4ce8220432660df228ddc9"
BIG = "34a2adeeea51afd6e7448e1ce7bc79093541d6ad2f071e991ee5bafa522e8c18"
PINS = [
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-projection-capsule-native-rank-reverse-selector",
        "d81b82e4f6dde858c651eb5e8875ab842e2b313d024e1123fe70aac2ed9edace"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-projection-capsule-interpolation-selector",
        "b3ca2c1f2de285d2be41d3bc3a663b54851d13760dab49ff8d35083e216aa4ab"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-tri-two-delta-unit-row-cross-selector",
        "0134189a6f84e564afaa2d87fddca8de7aadc24aa90dd1fb8d15e3bf316ce695"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-t32-delta-unit-literal-ninth-pivot-selector",
        "3a17c965d7abead7f30e0b6a56c0b762108d33f5a1f5af8d5f164dd5a2fda4d4"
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
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-t9-delta-drop-fixed-pencil-selector",
        "c04d2859664533cba54591e551834278d7507c31c1ac2204306015d757107ae0"
    ]
]
FILES = {
    "tri": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-guarded-rank-zero-triangular-preprocessing/receipt.txt",
        "c6e36f2517137b9b4a8c2475cae232faeea52dbea825667146a67fe3de6ed90e"
    ],
    "native": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-projection-capsule-native-rank-reverse-selector/replay.py",
        "40197e04ae46e44e4dc5d798de4a8648d8110fc5eff44261248355615ce3f070"
    ],
    "native_result": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-projection-capsule-native-rank-reverse-selector/RESULT.sha256",
        "3d7fa9deac98724741f6410f811310f9f736b34d6a5c4b42557240d60924b313"
    ],
    "native_rank": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-projection-capsule-native-rank-reverse-selector/receipt-tri1640-rank.txt",
        "8b7689f5faed60674ff401a76e937a52a8078475b6eb9d9e0a4a59d52438bb39"
    ],
    "native_reverse": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-projection-capsule-native-rank-reverse-selector/receipt-tri1640-reverse.txt",
        "f4b1ad7bd28482a898f0b6a3252ac1ff2a1154aeb019ee39a9abce479dacd421"
    ],
    "projection_result": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-projection-capsule-interpolation-selector/RESULT.sha256",
        "f82506daf2772d2406f3750d5edd3c52c7b7f7981adc31364fccce9402921283"
    ],
    "projection_summary": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-projection-capsule-interpolation-selector/receipt-tri1641.txt",
        "8a975b6e75dd5f645bd4c4b51bcf2a193ec82bae0a49458cabc4273a17edb8cc"
    ],
    "tri2": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-tri-two-delta-unit-row-cross-selector/replay.py",
        "c6596c48decfe4a944dd08c96be6fd59e7db7d77dcdb10faa1188408dcc7aee3"
    ],
    "t32": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-t32-delta-unit-literal-ninth-pivot-selector/replay.py",
        "23de389ed6f8a171c7ee6d348b7272cb913596cbbd60d00f8894e09957a33dcf"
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
    ],
    "t9old": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-t9-delta-drop-fixed-pencil-selector/receipt.txt",
        "b3860b91a914524270a5a00ec15a45fe56a13ad016afc3332a91ebc83e3fa512"
    ]
}
CAPS = {
    "tri1641": ("0d68a374c84496ecfd8a2f0809d065f1a1ac96d795458ce24ac781e944e701fc",
                "24d49a6280997de31052c2e68bbb45ae1dd5ad659ee03b40783a9a816729c19a",1641),
}
incoming = 0
_KEEP = []

def cap(kind,limit):
    _,hard=resource.getrlimit(kind)
    if hard!=resource.RLIM_INFINITY:
        limit=min(hard,limit)
    resource.setrlimit(kind,(limit,limit))

def timeout(_sig,_frame):
    raise SystemExit("OPEN fixed residual resource limit")

def checked(path,digest):
    global incoming
    with path.open("rb") as src:
        out=src.read(1024*1024-incoming+1)
    incoming+=len(out)
    assert incoming<=1024*1024 and sha256(out).hexdigest()==digest,path
    return out

def section(src,lo,hi):
    assert src.count(lo)==src.count(hi)==1
    tail=src.split(lo,1)[1]
    assert hi in tail
    return lo+tail.split(hi,1)[0]

def library(data,tr,quo):
    loader=section(data["native"],"def load_capsule(path,mode,C):\n","class Native:\n")
    tri=section(data["tri2"],"def kernels(data,tr,quo):\n","def direct(alg,R,K,s,w,delta,U,V,raw,M,wire):\n")
    env=dict(globals())
    exec(compile(loader+tri,"verified-capsule-and-original-fixed-fibre-helpers","exec"),env)
    coeff,alg,raw,pad,fibre=env["kernels"](data,tr,quo)
    return coeff,alg,raw,pad,fibre,env

def main():
    assert __debug__ and 3<=len(sys.argv)<=4 and sys.argv[1] in ("t24-low-rank","t9-unit")
    is24=sys.argv[1]=="t24-low-rank"
    t=24 if is24 else 9
    cap(resource.RLIMIT_AS,1024**3)
    cap(resource.RLIMIT_CPU,8)
    cap(resource.RLIMIT_FSIZE,20*1024)
    signal.signal(signal.SIGALRM,timeout)
    signal.setitimer(signal.ITIMER_REAL,10)
    root=Path(sys.argv[3]) if len(sys.argv)==4 else Path(__file__).resolve().parent.parent
    for slug,h in PINS:
        folder=root/slug
        for ln in checked(folder/"SHA256SUMS",h).decode("ascii").splitlines():
            h,n=ln.split("  ",1)
            assert Path(n).name==n
            checked(folder/n,h)
    data={k:checked(root/n,h).decode("utf-8") for k,(n,h) in FILES.items()}
    tri,quo=(data[k].splitlines() for k in ("tri","quo"))
    assert tri[-1]=="READY guarded triangular preprocessing only "+LEDGER
    rec=[s for s in tri if s.startswith(("BASE ","TRIPLES ","TRI "))]
    assert len(rec)==7 and sha256("".join(s+"\n" for s in rec).encode("ascii")).hexdigest()==LEDGER
    assert rec[2].split()[:3]==["TRI","1642","1"]
    rawq=bytes.fromhex(rec[2].split()[3])
    assert len(rawq)==1643 and sha256(rawq).hexdigest()==BIG_PRE
    tag,v=rec[1].split()
    tr=bytes.fromhex(v)
    assert tag=="TRIPLES" and len(tr)==324 and all(a<P for a in tr)
    rank,rev=(data[k].splitlines() for k in ("native_rank","native_reverse"))
    assert "OPEN rank-at-most-one 1 1 scale 1701" in rank and "OPEN rank-at-most-one 1 1 scale 1701" in rev
    assert "native geometric radical / finite rank-two / zero-first / low-rank / true inverse candidates 19680 19679 0 1 19679" in rev
    assert "native finite rank-two ordered-reverse necessary survivors 0" in rev
    assert "OPEN separate T=9; not tested by this off-T9 scope" in rev
    assert CAPS["tri1641"][0] in data["projection_summary"].splitlines()[0]
    assert data["t9old"].splitlines()[0]=="fixed T=9 Delta 2b2329 roots 3 42 admitted rank-zero witness 23 old witness Delta 24"

    coeff,alg,rawfun,pad,fibre,env=library(data,tr,quo)
    C,z,o,T,Delta,U,V,W,wire,exact=coeff
    base=exact(C(list(rawq)),T-5)
    assert base.degree()==1641 and sha256(bytes.fromhex(wire(base))).hexdigest()==BIG
    site=T-t
    assert (base%site).is_zero()
    def at(f):
        a=[]
        for v in f:
            u=v%site
            a.append(0 if u.is_zero() else int(u[0]))
        return C(a)
    from flint import fmpz_mod_ctx
    K=fmpz_mod_ctx(P)
    _KEEP.append(K)
    rawcap=env["load_capsule"](Path(sys.argv[2]),"tri1641",C)
    *six,R23,E=map(at,rawcap)
    U,V=tuple(map(at,U)),tuple(map(at,V))
    delta=at(Delta)
    assert delta.degree()==2 and R23.degree()==18 and E.degree()==6
    assert delta[2]!=K(0) and E[6]!=K(0)
    Q=exact(R23,E)
    assert Q.degree()==12
    qpole=delta*(K(1)/delta[2])
    def norm(v):
        a,b=(list((v%qpole).coeffs())+[K(0),K(0)])[:2]
        return a*a-qpole[1]*a*b+qpole[0]*b*b
    assert norm(U[0])!=K(0) and norm(U[2])!=K(0)
    if not is24:
        assert delta==41*(T-3)*(T-42) and wire(delta)=="2b2329"
    H=alg["H"](C,K)
    raw=rawfun(H,delta,U,V)
    f,g=tuple(pad(v,z) for v in raw)
    M=env["matrix"](f,g)
    assert (M[0][0],M[0][1],M[0][2],M[1][1],M[1][2],M[2][2])==tuple(six)
    assert alg["bezout"](f,g)==R23*(delta**9)

    square=exact(Q,Q.gcd(Q.derivative()))
    square=square*(K(1)/square[square.degree()])
    overlap=square.gcd(delta)
    paid=exact(square,overlap)
    assert paid.gcd(delta)==o and paid.gcd(paid.derivative())==o
    print("fixed T",t,"Q/squarefree/Delta-paid degrees",Q.degree(),square.degree(),paid.degree(),
          "removed actual Delta factor",wire(overlap),flush=True)
    if is24:
        assert overlap==o and paid.degree()==12
        crosses=tuple(env["cross"](M[i],M[j],paid) for i,j in combinations(range(3),2))
        low=paid
        for w in crosses:
            for a in w:
                low=low.gcd(a)
        assert low.degree()==1 and all((a%low).is_zero() for w in crosses for a in w)
        print("only original low-rank r factor",wire(low),"rank-two complement not retested",flush=True)
        target=low
    else:
        assert overlap.degree()>=1
        target=paid
        print("all actual Delta-unit T9 r support after saturation only",wire(target),flush=True)

    factors=env["factors"](target,C,K,1,wire,12,alg["modpow"])
    count=0
    for J in factors:
        assert J.gcd(delta)==o
        order=env["multiplicity"](R23,J,exact)
        count+=J.degree()*fibre(alg,C,K,J,order,delta,U,V,raw,wire)
    assert 0<=count<=target.degree()*3
    print("fixed",sys.argv[1],"geometric r/b candidates after full original reverse",count,flush=True)
    if count:
        print("OPEN fixed residue support only, no actual tableau lift",flush=True)
    else:
        print("EMPTY",sys.argv[1],"under its exact paid ingress",flush=True)

if __name__ == "__main__":
    main()
    sys.stdout.flush()
    sys.stderr.flush()
    os._exit(0)
