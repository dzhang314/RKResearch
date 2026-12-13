"""One fixed T=5 Delta-drop high-read and rational reverse support check."""
from hashlib import sha256
from pathlib import Path
import resource
import signal
import sys

P = 47
LEDGER = "96f46b18a7543b1a0f7b12c96cb532f03f1619ea29844a2f45aa6688ff3ae0e3"
PINS = [
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-polynomial-inverse-projection",
        "4c35cb58a46b4552c31c7e0644dbc0f0689625ab63cfe8447f7312285962cb6d"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-five-scale-exact-vertical-selector",
        "d7a26d4f8a60964de0ce66a2344eee0509bebc54f07acba278669d3c8ba1d186"
    ]
]
RECEIPTS = [
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-five-scale-exact-vertical-selector/receipt.txt",
        "18c96f668c50e3e2c972552066749895b7b5c399eb6bc9b2d3fbacefd652e4e2"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-guarded-rank-zero-triangular-preprocessing/receipt.txt",
        "c6e36f2517137b9b4a8c2475cae232faeea52dbea825667146a67fe3de6ed90e"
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

def power(a,n):
    out = (1,)
    for _ in range(n):
        out = mul(out,a)
    return out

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

def power(a,n):
    b = (1,)
    for _ in range(n):
        b = mul(b,a)
    return b

def powmod(a,n,m):
    b = pd((1,),m)[1]
    a = pd(a,m)[1]
    while n:
        if n&1:
            b = pd(mul(b,a),m)[1]
        n >>= 1
        a = pd(mul(a,a),m)[1]
    return b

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
    w,tri = (checked(root/n,h).decode("ascii").splitlines() for n,h in RECEIPTS)
    assert len(w) == 4 and w[2] == (
        "vertical exact degree 4 wire 1e202a2e01 nonvertical complement 2a01 base vertical 1e202a2e01"
    )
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
    print("one fixed scale T=5, full Delta drop factor",wire(delta),"r roots",1,19,flush=True)
    for r,known in ((1,((6,5),(2,33),(12,10))),(19,((17,22),(20,1),(44,21)))):
        hi = tuple((at(u,r),at(v,r)) for _,u,v in read)
        assert hi == known and all((7*a+b)%P == 0 for a,b in hi) and hi[0][0]
        b = -hi[0][1]*pow(hi[0][0],-1,P)%P
        assert b == 7
        print("actual high-read r",r,"U,V",hi,"forced B3/B4",b,flush=True)

    D = sc(pt((-1,20,-120,300,-330,132)),pow(132,-1,P))
    assert D == (21,3,29,45,21,1)
    W = pt((0,0,0,10,-15,6))
    X = (0,1)
    xm = pt((-1,1))
    B = exact(sub(W,(1,)),xm)
    assert B == pt((1,1,1,-9,6))
    A = sub((1,),B)
    b = 7
    d = (b-22)%P
    L = sc(B,d)
    f,G1,G2 = (),(),()
    for i,c in enumerate(D):
        sd = exact(sub(power(X,i),W),xm)
        term = sc(mul(power(L,i),power(A,5-i)),c)
        f = add(f,mul(sd,term))
        G1 = add(G1,term)
        G2 = add(G2,mul(power(X,i),term))
    assert dg(f) <= 24 and f
    f = exact(f,mul(B,(0,0,0,1)))
    assert dg(f) <= 17 and f[0] == 10*pow(d,5,P)%P and f[0]
    linear = gcd(f,sub(powmod(X,P,f),pd(X,f)[1]))
    assert linear[-1] == 1 and gcd(linear,derivative(linear)) == (1,)
    guard = (1,)
    for a in (X,xm,B,A,W,G1,G2):
        guard = mul(guard,a)
    gone = gcd(linear,guard)
    g = exact(linear,gone)
    assert g[-1] == 1 and gcd(g,guard) == (1,)
    print("fixed b ratio degree",dg(f),"wire",wire(f),"rational support",wire(linear),
          "guard-removed",wire(gone),"surviving ratio",wire(g),flush=True)
    if g == (1,):
        print("EMPTY both T=5 Delta-drop pairs by genuine rational reverse clock guards",flush=True)
    else:
        print("OPEN fixed rational ratio support for both r pairs; no physical lift",flush=True)

if __name__ == "__main__":
    main()
