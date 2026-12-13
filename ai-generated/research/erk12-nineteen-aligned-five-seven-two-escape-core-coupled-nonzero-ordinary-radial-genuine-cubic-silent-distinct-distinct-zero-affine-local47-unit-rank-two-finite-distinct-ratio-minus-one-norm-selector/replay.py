"""Held exact multiplication norm at the single fixed ratio s=-1, no search."""
from ast import literal_eval
from hashlib import sha256
from itertools import permutations
from pathlib import Path
import re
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
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-fixed-line-universal-base-safe-deflation",
        "6ebe5f92f5a92ec5081201a0627bbe7ca2cd9fbf03716d718c319fdf0f72819e"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-canonical-scale-envelope-and-rank-zero-from-receipts",
        "972d55e1d11b11959c32a2b692dabacb139350f4b341b8f4400d12c4945a0049"
    ]
]
RECEIPTS = [
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-guarded-rank-zero-triangular-preprocessing/receipt.txt",
        "c6e36f2517137b9b4a8c2475cae232faeea52dbea825667146a67fe3de6ed90e"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-both-poles-rank-zero-delta-support-selector/receipt.txt",
        "774015551f76e1e54518699285b640cf72e869437dc7e382bbd949c0340925c3"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-rank-zero-fixed-degree-thirteen-transverse-pilot/receipt.txt",
        "21e2aa96e4cf47f74bb6f8f0d6d1d4b9aa3296ab51f4a08925e2f8dc24825998"
    ]
]
BLOCKS = ((1642,1),(5,2),(12,3),(4,4),(1,5))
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

def compose(a,z):
    out = ()
    for x in reversed(a):
        out = add(mul(z,out),c(x))
    return out

def qt(a):
    # Each entry is a canonical T-polynomial; this trims the rho degree only.
    out = list(a)
    while out and not out[-1]:
        out.pop()
    return tuple(out)

def qa(a,b):
    return qt(add(a[i] if i < len(a) else (),b[i] if i < len(b) else ())
              for i in range(max(len(a),len(b))))

def qs(a,k):
    return qt(sc(x,k) for x in a)

def qm(a,b):
    if not a or not b:
        return ()
    u = [()]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if y:
                    u[i+j] = add(u[i+j],mul(x,y))
    return qt(u)

def divide_rho(a,b):
    # b is monic in rho, with ground-field coefficients; no T division.
    assert b and b[-1] == 1
    if len(a) < len(b):
        return (),a
    v = list(a)
    u = [()]*(len(a)-len(b)+1)
    for i in reversed(range(len(u))):
        x = v[i+len(b)-1]
        u[i] = x
        if x:
            for j,y in enumerate(b):
                v[i+j] = sub(v[i+j],sc(x,y))
    assert not any(v[len(b)-1:])
    u,v = qt(u),qt(v)
    assert a == qa(qm(u,tuple(c(x) for x in b)),v)
    return u,v

def det(a,plus,times,neg,zero,one):
    n = len(a)
    assert n in (3,5) and all(len(row) == n for row in a)
    out = zero
    for ix in permutations(range(n)):
        k = sum(ix[i]>ix[j] for i in range(n) for j in range(i+1,n))
        v = one
        for i in range(n):
            v = times(v,a[i][ix[i]])
            if not v:
                break
        out = plus(out,neg(v) if k % 2 else v)
    return out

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
        out = src.read(256*1024-incoming+1)
    incoming += len(out)
    assert incoming <= 256*1024, "input cap"
    assert sha256(out).hexdigest() == digest,path
    return out

def dec(w,n):
    b = bytes.fromhex(w)
    assert len(b) == n and all(x < P for x in b)
    return b

def wire(a):
    return bytes(a).hex() if a else "-"

def get_inputs(root):
    for slug,digest in PINS:
        d = root/slug
        for line in checked(d/"SHA256SUMS",digest).decode("ascii").splitlines():
            h,n = line.split("  ",1)
            assert Path(n).name == n
            checked(d/n,h)
    tri,dz,site = (checked(root/n,h).decode("ascii").splitlines() for n,h in RECEIPTS)
    assert tri[-1] == "READY guarded triangular preprocessing only "+LEDGER
    rec = [s for s in tri if s.startswith(("BASE ","TRIPLES ","TRI "))]
    assert len(rec) == 7
    assert sha256("".join(s+"\n" for s in rec).encode("ascii")).hexdigest() == LEDGER
    tag,bits = rec[1].split()
    assert tag == "TRIPLES"
    tr = dec(bits,324)
    scales = []
    for line,(n,m) in zip(rec[2:],BLOCKS,strict=True):
        tag,nn,mm,q,j = line.split()
        assert tag == "TRI" and (int(nn),int(mm)) == (n,m)
        a = tuple(dec(q,n+1))
        assert a[-1] == 1
        dec(j,n*m)
        scales.append(a)
    ds = [s for s in dz if s.startswith("OPEN-factor ")]
    assert len(ds) == 5
    for line,n in zip(ds,(1,1,1,2,4),strict=True):
        _,nn,m,q,j = line.split()
        assert (int(nn),int(m)) == (n,1)
        a = tuple(dec(q,n+1))
        assert a[-1] == 1 and dec(j,2*n)[n:] == bytes([1]+[0]*(n-1))
        scales.append(a)
    pat = r"one pinned scale/r pair (\([^()]+\)) (\([^()]+\)) canonical F=0,"
    m = re.match(pat,site[0])
    assert m and "canonical M row-major exact residue coordinates "+str(((),)*12) in site
    a,b = (literal_eval(s) for s in m.groups())
    assert len(a) == 14 and a[-1] == 1 and len(b) == 13
    assert all(type(x) is int and 0 <= x < P for x in a+b)
    scales.append(a)
    assert sum(map(dg,scales)) == 1686
    return tr,scales

def main():
    assert __debug__ and len(sys.argv) <= 2
    cap(resource.RLIMIT_AS,128*1024**2)
    cap(resource.RLIMIT_FSIZE,16*1024)
    cap(resource.RLIMIT_CPU,18)
    signal.signal(signal.SIGALRM,timeout)
    signal.setitimer(signal.ITIMER_REAL,20)
    root = Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).resolve().parent.parent
    tr,scales = get_inputs(root)
    q0 = (10,16,28,7,1)
    q2 = mul(mul((9,1),(14,1)),(45,23,1))
    qb = mul(q0,q2)
    assert dg(q0) == dg(q2) == 4 and gcd(q0,q2) == (1,)
    assert gcd(qb,derivative(qb)) == (1,)

    def cols(a):
        a0,a1,a2 = a
        f2 = add(add(a0,sc(a1,2)),sc(a2,4))
        a,b = exact(a0,q0),exact(f2,q2)
        assert dg(a) <= 7 and dg(b) <= 7 and dg(a2) <= 11
        assert a0 == mul(a,q0)
        assert a1 == sub(sc(sub(mul(b,q2),mul(a,q0)),pow(2,-1,P)),sc(a2,2))
        return a,b,a2

    raw = [[tuple(pt(tr[i*108+j*36+k*12:i*108+j*36+(k+1)*12])
                    for k in range(3)) for j in range(3)] for i in range(3)]
    rows = [[cols(tuple(sc(x,k) for x in r)) for r in block]
            for k,block in zip((1,2,10),raw,strict=True)]
    assert rows[0][0] == rows[1][0] == rows[2][0]

    D = sc(pt((-1,20,-120,300,-330,132)),pow(132,-1,P))
    assert D == (21,3,29,45,21,1) and compose(D,pt((1,-1))) == sc(D,-1)
    s = -1
    w = 6*s**5-15*s**4+10*s**3
    assert w % P == 16
    u = pow(s-1,-1,P)
    R = sc(sub(compose(D,pt((0,s))),sc(D,w)),u)
    assert dg(R) == 5 and R[-1] == (-15)%P
    E = monic(R)
    assert sc(E,R[-1]) == R

    def ell(z):
        a = [(1,)]*5
        for j in reversed(range(1,5)):
            a[j-1] = add(c(D[j]),mul(z,a[j]))
        assert sub(c(D[0]),compose(D,z)) == sc(mul(z,a[0]),-1)
        assert all(sub(a[j-1],mul(z,a[j])) == c(D[j]) for j in range(1,5))
        assert all(dg(x) <= 4-i for i,x in enumerate(a))
        return a

    v1,v2 = ell(pt((1,-1))),ell(pt((1,-s)))
    L = [sc(sub(sc(a,w),b),u) for a,b in zip(v1,v2,strict=True)]
    a,b1,b2,b3,b4 = L
    assert b4 == c((w-1)*u) == (16,) and b4
    assert b3 == add(mul(pt((22,-1)),b4),(0,1))
    m = (sub(a,sc(b4,D[1])),b1,b2)

    def prod(a,b):
        # a in F47[T], b in F47[rho].
        return qt(sc(a,x) for x in b)

    M = [[qa(qa(prod(d,h),qs(prod(v,b3),-1)),qs(prod(z,b4),-1))
          for d,v,z in zip(*block,strict=True)]
         for h,block in zip(m,rows,strict=True)]
    assert all(dg(p) <= cap0 for row in M for entry,cap0 in zip(row,(7,7,11),strict=True)
               for p in entry)
    pol = det(M,qa,qm,lambda a:qs(a,-1),(),((1,),))
    assert dg(pol) <= 12 and all(dg(p) <= 25 for p in pol)
    print("ratio",s,"W",w%P,"B4",b4[0],"reverse leader",R[-1],
          "monic reverse rho wire",wire(E),"det rho degree",dg(pol),flush=True)

    columns = []
    for j in range(5):
        shifted = ((),)*j+pol if pol else ()
        _,rem = divide_rho(shifted,E)
        assert len(rem) <= 5
        columns.append(rem+((),)*(5-len(rem)))
    N = det([list(row) for row in zip(*columns,strict=True)],add,mul,
            lambda a:sc(a,-1),(),(1,))
    assert dg(N) <= 125
    print("monic-reverse multiplication-norm degree",dg(N),"wire",wire(N),flush=True)
    if not N:
        print("OPEN zero witness; global nonidentity undetermined",flush=True)
        return
    print("exact padded Sylvester scalar",pow(R[-1],12,P),
          "global nonidentity proved",flush=True)
    Nm = monic(N)
    G = (1,)
    degrees = []
    for a in scales:
        j = gcd(Nm,pd(a,Nm)[1])
        G = exact(mul(G,j),gcd(G,j))
        degrees.append(dg(j))
    assert G[-1] == 1 and dg(G) <= dg(N) and gcd(G,derivative(G)) == (1,)
    assert mul(G,exact(Nm,G)) == Nm
    Gb = gcd(G,qb)
    print("admitted intersections",tuple(degrees),"union degree",dg(G),
          "wire",wire(G),"base-scale subfactor",wire(Gb),flush=True)
    if G == (1,):
        print("EMPTY s=-1 on paid scales; no admitted vertical scale",flush=True)
    else:
        print("OPEN s=-1 candidate scales and admitted vertical upper bound only; no scale dropped",
              flush=True)

if __name__ == "__main__":
    main()
