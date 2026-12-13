"""Seven literal quadratic-coefficient checks at the four known q2 scales."""
from hashlib import sha256
from pathlib import Path
import resource
import signal
import sys

P = 47
LEDGER = "96f46b18a7543b1a0f7b12c96cb532f03f1619ea29844a2f45aa6688ff3ae0e3"
PINS = [
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-five-scale-exact-vertical-selector",
        "d7a26d4f8a60964de0ce66a2344eee0509bebc54f07acba278669d3c8ba1d186"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-fixed-line-universal-base-safe-deflation",
        "6ebe5f92f5a92ec5081201a0627bbe7ca2cd9fbf03716d718c319fdf0f72819e"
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

def main():
    assert __debug__ and len(sys.argv) <= 2
    cap(resource.RLIMIT_AS,128*1024**2)
    cap(resource.RLIMIT_CPU,4)
    cap(resource.RLIMIT_FSIZE,16*1024)
    signal.signal(signal.SIGALRM,timeout)
    signal.setitimer(signal.ITIMER_REAL,5)
    root = Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).resolve().parent.parent
    for slug,h in PINS:
        d = root/slug
        for line in checked(d/"SHA256SUMS",h).decode("ascii").splitlines():
            h,n = line.split("  ",1)
            assert Path(n).name == n
            checked(d/n,h)
    w,tri = (checked(root/n,h).decode("ascii").splitlines() for n,h in RECEIPTS)
    assert len(w) == 4
    assert w[2] == "vertical exact degree 4 wire 1e202a2e01 nonvertical complement 2a01 base vertical 1e202a2e01"
    assert w[3] == "OPEN listed admitted vertical scales and nonvertical physical support"
    factors = ((14,1),(9,1),(45,23,1))
    q2 = mul(mul(*factors[:2]),factors[2])
    assert q2 == tuple(bytes.fromhex("1e202a2e01"))
    assert gcd(q2,derivative(q2)) == (1,)
    assert (23*23-4*45)%P == 20 and pow(20,23,P) == P-1
    assert tri[-1] == "READY guarded triangular preprocessing only "+LEDGER
    rec = [s for s in tri if s.startswith(("BASE ","TRIPLES ","TRI "))]
    assert len(rec) == 7
    assert sha256("".join(s+"\n" for s in rec).encode("ascii")).hexdigest() == LEDGER
    tag,t = rec[1].split()
    tr = bytes.fromhex(t)
    assert tag == "TRIPLES" and len(tr) == 324 and all(x < P for x in tr)
    raw = [[tuple(pt(tr[i*108+j*36+k*12:i*108+j*36+(k+1)*12])
                    for k in range(3)) for j in range(3)] for i in range(3)]
    rr = [[tuple(sc(x,w) for x in r) for r in block]
          for w,block in zip((1,2,10),raw,strict=True)]
    assert rr[0][0] == rr[1][0] == rr[2][0]
    scalars = [("Delta",rr[0][0])]
    scalars += [(name+str(i),rr[i][j]) for i in range(3)
                for j,name in ((1,"U"),(2,"V"))]
    print("fixed q2",wire(q2),"factors",tuple(wire(x) for x in factors),flush=True)
    J = q2
    for name,(p0,p1,p2) in scalars:
        val = add(add(p0,sc(p1,2)),sc(p2,4))
        deriv = add(p1,sc(p2,4))
        a,b,d = (pd(p,q2)[1] for p in (val,deriv,p2))
        assert not a
        J = gcd(J,b)
        print("scalar",name,"p(2)",wire(a),"p'(2)",wire(b),"p2",wire(d),flush=True)
    for name,(_,_,p2) in scalars[:3]:
        assert pd(p2,(14,1))[1] == ({"Delta":4,"U0":10,"V0":42}[name],)
    d2 = rr[0][0][2]
    drop = gcd(J,d2)
    units = exact(J,drop)
    rest = exact(q2,J)
    assert gcd(drop,units) == (1,) and gcd(rest,J) == (1,)
    assert gcd(units,d2) == (1,) and not pd(d2,drop)[1]
    print("common-double-scale",wire(J),"d2-unit",wire(units),"d2-drop",wire(drop),
          "unpaid-scale",wire(rest),flush=True)
    for f in factors:
        print("p2-field",wire(f),
              "coefficients",tuple((name,wire(pd(p[2],f)[1])) for name,p in scalars),flush=True)
    if J == q2:
        print("all four vertical scales force original z column to vanish at nonbase r",flush=True)
    else:
        print("OPEN coefficient identity not common to the entire q2 base",flush=True)

if __name__ == "__main__":
    main()
