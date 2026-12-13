"""Two fixed T=5 pencils: nonzero J3/F2 at both actual Delta roots."""
from hashlib import sha256
from pathlib import Path
import resource
import signal
import sys

P = 47
LEDGER = "96f46b18a7543b1a0f7b12c96cb532f03f1619ea29844a2f45aa6688ff3ae0e3"
PINS = [
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-global-inverse-cubic-syzygy",
        "40ad82bb5eb8720204f2fd9c352a9a0bc792f090b8f674f1ddf885dad3effaf7"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-t5-delta-drop-cancelled-line-selector",
        "696bf118797f0d113f59d69eeecb9f41951ea58fa3a7f3eed5929642d7bb2125"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-guarded-rank-zero-triangular-preprocessing",
        "43d30e72169ff80a5be6d9e07dc14257f357de6c7b06856ae967be466169b26c"
    ]
]
RECEIPTS = [
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-guarded-rank-zero-triangular-preprocessing/receipt.txt",
        "c6e36f2517137b9b4a8c2475cae232faeea52dbea825667146a67fe3de6ed90e"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-t5-delta-drop-cancelled-line-selector/receipt.txt",
        "4dcb3e1dcecd5736dff8a52c9878ab495db66566afaa708ec9bf49a19aab6feb"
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
    tri,w = (checked(root/n,h).decode("ascii").splitlines() for n,h in RECEIPTS)
    assert w[-1] == "EMPTY all four paid T=5 Delta-drop tuples by exact canonical lower read compensation"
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
    off = (32,13,5)
    for c,(d,u,v) in zip(off,read,strict=True):
        assert d == delta and add(sc(u,7),v) == sc(delta,c)
    D = sc(pt((-1,20,-120,300,-330,132)),pow(132,-1,P))
    assert D == (21,3,29,45,21,1)
    d0,d1,d2,d3,d4,_ = D
    b = 7
    a = b-d4
    for r,U0,F20,J30,chain in (
        (1,(6,2,12),(17,0,5,36),(19,22,29,30),((13,30,36),(28,),())),
        (19,(17,20,44),(17,1,28,20),(19,33,41,10),((26,29,40),(0,27),(26,))),
    ):
        U = tuple(at(row[1],r) for row in read)
        V = tuple(at(row[2],r) for row in read)
        assert U == U0 and U[0] and not at(delta,r)
        assert V == tuple((-b*u)%P for u in U)
        z,j,p = (pt((c,u)) for c,u in zip(off,U,strict=True))
        k = add(z,pc(d1))
        C = sub(pc(d3+d4*a),p)
        A = add(pc(a*a),C)
        B = add(sub(sc(p,a),j),pc(d2))
        G = add(sub(sc(j,a),k),pc(d1))
        psi = sub(sub(mul(p,A),sc(B,b)),G)
        assert psi == add(add(mul(p,sub(pc(d3),p)),sc(j,d4)),add(k,pc(-d2*b-d1)))
        chi = sub(sub(mul(j,C),pc(d0+a*d1)),sc(G,d4))
        F2 = add(mul(B,B),mul(A,psi))
        F1 = add(mul(G,B),mul(A,chi))
        second = add(sub(mul(p,k),mul(j,j)),sub(sc(j,d2),sc(p,d1)))
        J3 = sub(add(mul(G,G),mul(A,second)),mul(B,add(pc(d0),sc(k,a))))
        assert sub(mul(B,F1),mul(G,F2)) == mul(A,J3)
        assert (F2,J3) == (F20,J30) and dg(F2)==dg(J3)==3
        q = pd(F2,J3)[1]
        l = pd(J3,q)[1]
        c = pd(q,l)[1]
        assert (q,l,c) == chain and gcd(F2,J3) == (1,)
        if r == 1:
            assert F1 == (46,33,39,6) and gcd(F1,F2) == pt((-3,1))
            assert at(A,3)==at(B,3)==0 and at(G,3)==13 and at(J3,3)==13*13%P
        print("T=5 r",r,"compensated U",U,"F1,F2,J3",F1,F2,J3,
              "Euclidean chain",chain,"gcd unit",flush=True)
    print("nonzero projection witness at both T=5 Delta roots; no scale projection built",flush=True)

if __name__ == "__main__":
    main()
