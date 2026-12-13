"""Held exact polynomial cancellation and four original inverse-line tuple checks."""
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import resource
import signal
import sys

P = 47
LEDGER = "96f46b18a7543b1a0f7b12c96cb532f03f1619ea29844a2f45aa6688ff3ae0e3"
PINS = [
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-t5-delta-drop-rational-ratio-selector",
        "e617a07cf62113183d9b04eb26bbfdb24ea706aa208f657ee2cb071896f13e3c"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-guarded-rank-zero-triangular-preprocessing",
        "43d30e72169ff80a5be6d9e07dc14257f357de6c7b06856ae967be466169b26c"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-rank-zero-pivot-guard-removed",
        "bbf26f45d9d6ee7cd9b0c19e3027cd320b7de264aa4655294686b87102ffdce6"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-polynomial-inverse-projection",
        "4c35cb58a46b4552c31c7e0644dbc0f0689625ab63cfe8447f7312285962cb6d"
    ]
]
RECEIPTS = [
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-t5-delta-drop-rational-ratio-selector/receipt.txt",
        "094c290c1a7ddab530c3639e6c9370b2bbe1e322a9809cdd34eb544eaca71cf7"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-guarded-rank-zero-triangular-preprocessing/receipt.txt",
        "c6e36f2517137b9b4a8c2475cae232faeea52dbea825667146a67fe3de6ed90e"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-guarded-rank-zero-triangular-preprocessing/replay.py",
        "7c46f064d61ab67748479cb9fc4260e4dc3f5c41b746e0fef0a43716ca848c10"
    ]
]
incoming = 0

def dg(a):
    return len(a)-1

def pt(a):
    v = [x % P for x in a]
    while v and v[-1] == 0:
        v.pop()
    return tuple(v)

def c(a):
    return pt((a,))

def sc(a,k):
    return pt(x*k for x in a)

def add(a,b):
    n = max(len(a),len(b))
    return pt((a[i] if i < len(a) else 0)+(b[i] if i < len(b) else 0)
              for i in range(n))

def sub(a,b):
    return add(a,sc(b,-1))

def mul(a,b):
    if not a or not b:
        return ()
    v = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                v[i+j] += x*y
    return pt(v)

def pd(a,b):
    assert b
    if len(a) < len(b):
        return (),a
    a = list(a)
    u = pow(b[-1],-1,P)
    out = [0]*(len(a)-len(b)+1)
    for i in reversed(range(len(out))):
        x = a[i+len(b)-1]*u % P
        out[i] = x
        if x:
            for j,y in enumerate(b):
                a[i+j] = (a[i+j]-x*y) % P
    assert not any(a[len(b)-1:])
    return pt(out),pt(a[:len(b)-1])

def exact(a,b):
    q,r = pd(a,b)
    assert not r and mul(q,b) == a
    return q

def monic(a):
    assert a
    return sc(a,pow(a[-1],-1,P))

def gcd(a,b):
    while b:
        a,b = b,pd(a,b)[1]
    return monic(a) if a else ()

def derivative(a):
    return pt(i*a[i] for i in range(1,len(a)))

def pc(a):
    return pt((a,))

def wire(a):
    return bytes(a).hex() if a else "-"

def checked(path,digest):
    global incoming
    with path.open("rb") as src:
        raw = src.read(256*1024-incoming+1)
    incoming += len(raw)
    assert incoming <= 256*1024
    assert sha256(raw).hexdigest() == digest,path
    return raw

def cap(kind,limit):
    _,hard = resource.getrlimit(kind)
    if hard != resource.RLIM_INFINITY:
        limit = min(hard,limit)
    resource.setrlimit(kind,(limit,limit))

def timeout(_sig,_frame):
    raise SystemExit("OPEN requested cap")

def at(a,x):
    h = 0
    for c in reversed(a):
        h = (h*x+c)%P
    return h

def main():
    assert __debug__ and len(sys.argv) <= 2
    cap(resource.RLIMIT_AS,128*1024**2)
    cap(resource.RLIMIT_CPU,4)
    cap(resource.RLIMIT_FSIZE,16*1024)
    signal.signal(signal.SIGALRM,timeout)
    signal.setitimer(signal.ITIMER_REAL,5)
    root = Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).resolve().parent.parent
    for d,h in PINS:
        folder = root/d
        for line in checked(folder/"SHA256SUMS",h).decode("ascii").splitlines():
            h,n = line.split("  ",1)
            assert Path(n).name == n
            checked(folder/n,h)
    w,tri,law = (checked(root/n,h).decode("ascii").splitlines() for n,h in RECEIPTS)
    assert any("need(pivot*C.from_dict(vd)==u*C.from_dict(b3d)+v*C.from_dict(b4d)," in line
               for line in law)
    assert any("ad,b1d,b2d,b3d,b4d=md[1],md[0],md[3],md[6],md[9]" in line for line in law)
    assert len(w) == 5
    assert w[0] == "one fixed scale T=5, full Delta drop factor 1d0e04 r roots 1 19"
    assert w[1] == "actual high-read r 1 U,V ((6, 5), (2, 33), (12, 10)) forced B3/B4 7"
    assert w[2] == "actual high-read r 19 U,V ((17, 22), (20, 1), (44, 21)) forced B3/B4 7"
    assert w[3].endswith("rational support 2b2e01 guard-removed 01 surviving ratio 2b2e01")
    assert w[4] == "OPEN fixed rational ratio support for both r pairs; no physical lift"
    assert tri[-1] == "READY guarded triangular preprocessing only "+LEDGER
    rec = [s for s in tri if s.startswith(("BASE ","TRIPLES ","TRI "))]
    assert len(rec) == 7
    assert sha256("".join(s+"\n" for s in rec).encode("ascii")).hexdigest() == LEDGER
    tag,a = rec[1].split()
    tr = bytes.fromhex(a)
    assert tag == "TRIPLES" and len(tr) == 324 and all(x < P for x in tr)
    raw = [[tuple(pt(tr[i*108+j*36+k*12:i*108+j*36+(k+1)*12])
                    for k in range(3)) for j in range(3)] for i in range(3)]
    rr = [[tuple(sc(x,w) for x in row) for row in block]
          for w,block in zip((1,2,10),raw,strict=True)]
    assert rr[0][0] == rr[1][0] == rr[2][0]
    read = [[pt(at(x,5) for x in p) for p in row] for row in rr]
    delta = read[0][0]
    assert delta == (29,14,4) == sc(mul(pt((-1,1)),pt((-19,1))),4)
    assert gcd(delta,derivative(delta)) == (1,)
    ratio = tuple(bytes.fromhex("2b2e01"))
    assert ratio == mul(pt((-20,1)),pt((-28,1))) and gcd(ratio,derivative(ratio)) == (1,)
    low = (32,13,5)
    for c,(d,u,v) in zip(low,read,strict=True):
        assert d == delta and add(sc(u,7),v) == sc(delta,c)
    print("exact T=5 compensated low reads",low,"Delta",wire(delta),"ratio factor",wire(ratio),flush=True)

    D = sc(pt((-1,20,-120,300,-330,132)),pow(132,-1,P))
    assert D == (21,3,29,45,21,1)
    Pairs = {20:(21,44,(13,34,8)),28:(4,18,(41,13,27))}
    expected = {(20,1):(23,11,36),(20,19):(32,41,29),(28,1):(29,24,44),(28,19):(8,25,17)}
    for s,(rho,y,low_ell) in Pairs.items():
        W = (6*s**5-15*s**4+10*s**3)%P
        B = (W-1)*pow(s-1,-1,P)%P
        assert s not in (0,1) and B not in (0,1)
        assert rho == (-15*B*pow(1-B,-1,P))%P and y == s*rho%P
        assert rho and y and rho!=y and at(D,rho) and at(D,y) == W*at(D,rho)%P
        z1,z2 = (1-rho)%P,(1-y)%P
        dr,dy = at(D,z1),at(D,z2)
        assert dr == (-at(D,rho))%P and dy == (-at(D,y))%P
        l1 = exact(sub(D,pc(dr)),pt((-z1,1)))
        l2 = exact(sub(D,pc(dy)),pt((-z2,1)))
        L = sc(sub(sc(l1,W),l2),pow((s-1)*B,-1,P))
        assert dg(L) == 4 and L[-1] == 1 and L[-2] == 7
        q = mul(pt((-z1,1)),pt((-z2,1)))
        R,C = pd(mul(L,q),D)
        assert R == pt((7-D[4]+q[1],1))
        assert C == pc(rho*at(D,y)*pow(B,-1,P)) and C
        m = ((L[0]-D[1])%P,L[1],L[2])
        assert m == low_ell
        diff = tuple((x-c)%P for x,c in zip(m,low,strict=True))
        for r in (1,19):
            u = tuple(at(row[1],r) for row in read)
            assert not at(delta,r) and u[0]
            det = tuple((u[i]*diff[j]-u[j]*diff[i])%P for i,j in combinations(range(3),2))
            assert det == expected[s,r] and det[0]
            print("tuple s,r",s,r,"canonical low reads",m,"compensated 2x2 residues",det,flush=True)
    print("EMPTY all four paid T=5 Delta-drop tuples by exact canonical lower read compensation",
          flush=True)

if __name__ == "__main__":
    main()
