"""Held fixed TRI3 plus H13 only; reuse verified TRI2 row-cross arithmetic."""
from ast import literal_eval
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import os
import re
import resource
import signal
import sys
from time import monotonic

P = 47
D = (21,3,29,45,21,1)
LEDGER = "96f46b18a7543b1a0f7b12c96cb532f03f1619ea29844a2f45aa6688ff3ae0e3"
PINS = [
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-tri-two-delta-unit-row-cross-selector",
        "0134189a6f84e564afaa2d87fddca8de7aadc24aa90dd1fb8d15e3bf316ce695"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-delta-drop-remaining-scale-union-selector",
        "285974bac023250e2a114f40f1cd5afd97097f1ca8f8558c6f457c608c41f207"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-rank-zero-fixed-degree-thirteen-transverse-pilot",
        "7314978959227025ff22e6d06dcd8f02eb6ba2d158110438429e25fc7197c3fd"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-delta-unit-ninth-pivot-quotient-plan",
        "484afbb102c1704b0deab86ac6b7eeb72631663a23c43cae4907f0b1d9dc937f"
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
    ]
]
FILES = {
    "tri": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-guarded-rank-zero-triangular-preprocessing/receipt.txt",
        "c6e36f2517137b9b4a8c2475cae232faeea52dbea825667146a67fe3de6ed90e"
    ],
    "tri2": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-tri-two-delta-unit-row-cross-selector/replay.py",
        "c6596c48decfe4a944dd08c96be6fd59e7db7d77dcdb10faa1188408dcc7aee3"
    ],
    "tri2receipt": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-tri-two-delta-unit-row-cross-selector/receipt.txt",
        "5f125465f992ec46928da2fff0f63443c8168def1da0a98f9b6f4c62ac087340"
    ],
    "union": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-delta-drop-remaining-scale-union-selector/receipt.txt",
        "5c762ec200ba78a097c2abf46896333f121da5740e7e32d87e35bd961884f982"
    ],
    "h13": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-rank-zero-fixed-degree-thirteen-transverse-pilot/receipt.txt",
        "21e2aa96e4cf47f74bb6f8f0d6d1d4b9aa3296ab51f4a08925e2f8dc24825998"
    ],
    "t32": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-t32-delta-unit-literal-ninth-pivot-selector/replay.py",
        "23de389ed6f8a171c7ee6d348b7272cb913596cbbd60d00f8894e09957a33dcf"
    ],
    "t32receipt": [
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
ON_COMPONENT = "fixed setup"

def cap(kind,limit):
    _,hard = resource.getrlimit(kind)
    if hard != resource.RLIM_INFINITY:
        limit = min(hard,limit)
    resource.setrlimit(kind,(limit,limit))

def timeout(_sig,_frame):
    raise SystemExit("OPEN arithmetic time cap: "+ON_COMPONENT)

def checked(path,digest):
    global incoming
    with path.open("rb") as src:
        out = src.read(512*1024-incoming+1)
    incoming += len(out)
    assert incoming <= 512*1024 and sha256(out).hexdigest() == digest,path
    return out

def library(data,tr,quo):
    src = data["tri2"]
    lo,hi = "def kernels(data,tr,quo):\n","def main():\n"
    assert src.count(lo)==src.count(hi)==1
    tail = src.split(lo,1)[1]
    assert hi in tail
    fragment = lo+tail.split(hi,1)[0]
    env = dict(globals())
    exec(compile(fragment,"verified-TRI2-row-cross-kernel-only","exec"),env)
    coeff,alg,rawfun,pad,fibre = env["kernels"](data,tr,quo)
    # The authenticated coefficient, inverse, cross and fallback code is byte-identical.
    return coeff,alg,rawfun,pad,fibre,env["factors"],env["branch"]

def main():
    global ON_COMPONENT
    assert __debug__ and len(sys.argv)<=2
    cap(resource.RLIMIT_AS,1024**3)
    cap(resource.RLIMIT_CPU,42)
    cap(resource.RLIMIT_FSIZE,64*1024)
    signal.signal(signal.SIGALRM,timeout)
    deadline = monotonic()+45
    signal.setitimer(signal.ITIMER_REAL,45)
    root = Path(sys.argv[1]) if len(sys.argv)==2 else Path(__file__).resolve().parent.parent
    for slug,digest in PINS:
        folder = root/slug
        for ln in checked(folder/"SHA256SUMS",digest).decode("ascii").splitlines():
            h,n = ln.split("  ",1)
            assert Path(n).name == n
            checked(folder/n,h)
    data = {k:checked(root/n,h).decode("ascii") for k,(n,h) in FILES.items()}
    tri,quo,union = (data[k].splitlines() for k in ("tri","quo","union"))
    assert tri[-1] == "READY guarded triangular preprocessing only "+LEDGER
    rec = [s for s in tri if s.startswith(("BASE ","TRIPLES ","TRI "))]
    assert len(rec)==7 and sha256("".join(s+"\n" for s in rec).encode("ascii")).hexdigest()==LEDGER
    a = rec[4].split()
    assert len(a)==5 and a[:4]==["TRI","12","3","2c0e2513062a211303170f1201"]
    assert rec[3].split()[:4]==["TRI","5","2","12150c121401"]
    assert rec[-1].split()[:4]==["TRI","1","5","0f01"]
    q3wire = a[3]
    m = re.match(r"one pinned scale/r pair (\([^()]+\)) (\([^()]+\)) canonical F=0,",
                 data["h13"].splitlines()[0])
    assert m
    h13coeff = literal_eval(m.group(1))  # never identify the recorded r with any actual r
    assert len(h13coeff)==14 and all(type(x) is int and 0<=x<P for x in h13coeff)
    hwire = bytes(h13coeff).hex()
    assert hwire=="090716142c1a0c0e292b281e0101"
    assert f"fixed coverage block TRI3 12 (0, 0, 0, 0, 0) 12 12 {q3wire}" in union
    assert f"fixed coverage block H13 13 (0, 0, 0, 0, 0) 13 13 {hwire}" in union
    assert "fixed coverage block TRI5 1 (0, 0, 0, 0, 0) 1 1 0f01" in union
    unionwire = "122c220706240e1d16101008141c232c290a002607201c0c132201"
    assert "remaining scale union degree 26 wire "+unionwire in union
    assert ("Delta strata quadratic,linear,nonzero constant,identically zero "
            f"((26, '{unionwire}'), (0, '01'), (0, '01'), (0, '01'))") in union
    assert data["tri2receipt"].splitlines()[-1]=="EMPTY fixed paid TRI2 Delta-unit support by original inverse and reverse"
    assert data["t32receipt"].splitlines()[-1]=="EMPTY paid T=32 Delta-unit by original inverse/ordered reverse"

    tag,tt = rec[1].split()
    tr = bytes.fromhex(tt)
    assert tag=="TRIPLES" and len(tr)==324 and all(x<P for x in tr)
    coeff,alg,rawfun,pad,fibre,factors,branch = library(data,tr,quo)
    C,z,o,T,Delta,U,V,W,wire,exact = coeff
    q3,qH,q26,q1,q2small = tuple(C(list(bytes.fromhex(s))) for s in
                                 (q3wire,hwire,unionwire,"0f01","12150c121401"))
    assert q3.degree()==12 and qH.degree()==13 and q3.gcd(qH)==o
    q25 = q3*qH
    assert q25.degree()==25 and q25*q1==q26 and q25.gcd(q1)==o and q1==T-32
    q0 = C([10,16,28,7,1])
    q2 = (T+9)*(T+14)*C([45,23,1])
    assert q25.gcd(q0*q2*(T-5)*q1*q2small)==o
    assert q25.gcd(T-9)==o  # separate untested scale, not an inferred exclusion
    assert q25.is_monic() and q25.gcd(q25.derivative())==o

    from flint import fmpz_mod_ctx,fq_default_ctx,fq_default_poly_ctx
    F = fmpz_mod_ctx(P)
    components = (("TRI3",factors(q3,C,F,1,wire,12,alg["modpow"]),12),
                  ("H13",factors(qH,C,F,1,wire,13,alg["modpow"]),13))
    assert components[1][1]==(qH,)
    assert sum(len(gs) for _,gs,_ in components)<=13
    assert D == tuple((u*pow(132,-1,P))%P for u in (-1,20,-120,300,-330,132))
    def evD(x):
        y=z
        for c in reversed(D):
            y = y*x+c
        return y
    assert (evD(T)+evD(o-T)).is_zero()
    print("fixed TRI3/H13 aggregate only",q25.degree(),wire(q25),"closed T32 removed",wire(q1),flush=True)

    fin_total,open_total = 0,0
    for label,gs,degree in components:
        assert sum(Q.degree() for Q in gs)==degree
        print("fixed family",label,"scale factors",tuple((Q.degree(),wire(Q)) for Q in gs),flush=True)
        fin,op = 0,0
        for Q in gs:
            d=Q.degree()
            ON_COMPONENT=f"{label} degree {d} wire {wire(Q)}"
            left = deadline-monotonic()
            if left<=0:
                timeout(None,None)
            signal.setitimer(signal.ITIMER_REAL,min(left,18 if label=="H13" else 12))
            print("running fixed component",ON_COMPONENT,flush=True)
            if d==1:
                R,K = C,F
                def lift(u):
                    v = u%Q
                    return K(0 if v.is_zero() else int(v[0]))
                def kw(v):
                    return bytes([int(v)%P])
            else:
                K = fq_default_ctx(modulus=Q,var="a",fq_type="FQ_NMOD")
                R = fq_default_poly_ctx(K)
                t = K.gen()
                for _ in range(d):
                    t = t**P
                assert t==K.gen()
                def lift(u):
                    v = u%Q
                    return K(0) if v.is_zero() else K([int(x)%P for x in v.coeffs()])
                def kw(v):
                    s = bytes(int(x)%P for x in v.to_list())
                    assert len(s)<=d
                    return s.ljust(d,b"\0")
            def rwire(u):
                return "".join(kw(c).hex() for c in u.coeffs()) if not u.is_zero() else "-"
            _KEEP.extend((Q,R,K))
            unresolved,n,compare_disabled = branch(alg,rawfun,pad,fibre,R,K,d,lift,rwire,
                                                   Delta,U,V,True)
            # The single cross/full-b comparison was already performed in TRI2.
            assert compare_disabled
            if unresolved:
                op += d
            fin += d*n
            signal.setitimer(signal.ITIMER_REAL,max(0.000001,deadline-monotonic()))
        assert 0<=op<=degree and 0<=fin<=18*(degree-op)
        print("fixed family complete",label,"whole OPEN scale degree",op,
              "finite necessary r,b",fin,flush=True)
        fin_total += fin
        open_total += op
    assert 0<=open_total<=25 and 0<=fin_total<=18*(25-open_total)
    print("fixed TRI3/H13 total whole OPEN scales / finite pairs",open_total,fin_total,flush=True)
    if open_total or fin_total:
        print("OPEN fixed degree-25 residue support only; no original tableau lift",flush=True)
    else:
        print("EMPTY paid TRI3/H13 fixed degree-25 Delta-unit support",flush=True)

if __name__ == "__main__":
    main()
    sys.stdout.flush()
    sys.stderr.flush()
    os._exit(0)
