"""Held three canonical high-minor remainders, at most one small resultant."""
from ast import literal_eval
from hashlib import sha256
from itertools import combinations,permutations
from pathlib import Path
import re
import resource
import signal
import sys

P = 47
LEDGER = "96f46b18a7543b1a0f7b12c96cb532f03f1619ea29844a2f45aa6688ff3ae0e3"
PINS = [
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-finite-distinct-delta-drop-hasse-compensated-plane",
        "e670365f30683fe7d2319c5cb0d2a35b07bf4f477c0218e8974168cf217dbdd6"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-canonical-scale-envelope-and-rank-zero-from-receipts",
        "972d55e1d11b11959c32a2b692dabacb139350f4b341b8f4400d12c4945a0049"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-fixed-line-universal-base-locus",
        "2f0ae4ce2f588e94303a5be90401a5e01301861c7df58cfa6288ac0b1a4d1b88"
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

def at(a,x):
    h = 0
    for c in reversed(a):
        h = (h*x+c)%P
    return h

def poly_power(a,n):
    z = (1,)
    for _ in range(n):
        z = mul(z,a)
    return z

def rt(a):
    v = list(a)
    while v and not v[-1]:
        v.pop()
    return tuple(v)

def ra(a,b):
    return rt(add(a[i] if i < len(a) else (),b[i] if i < len(b) else ())
              for i in range(max(len(a),len(b))))

def rs(a,b):
    return rt(mul(x,b) for x in a)

def rm(a,b):
    if not a or not b:
        return ()
    z = [()]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            z[i+j] = add(z[i+j],mul(x,y))
    return rt(z)

def profile(a):
    return max((dg(x) for x in a),default=-1),dg(a)

def negate(a):
    return rs(a,(P-1,))

def atT(a,t):
    return pt(at(x,t) for x in a)

def atr(a,r):
    h = ()
    for x in reversed(a):
        h = add(sc(h,r),x)
    return h

def rder(a):
    return rt(sc(a[j],j) for j in range(1,len(a)))

def det(a):
    n = len(a)
    assert 2 <= n <= 6 and all(len(row)==n for row in a)
    z = ()
    for ix in permutations(range(n)):
        h = (1,)
        for i in range(n):
            h = mul(h,a[i][ix[i]])
            if not h:
                break
        if sum(ix[i]>ix[j] for i in range(n) for j in range(i+1,n))%2:
            h = sc(h,-1)
        z = add(z,h)
    return z

def main():
    assert __debug__ and len(sys.argv) <= 2
    cap(resource.RLIMIT_AS,128*1024**2)
    cap(resource.RLIMIT_FSIZE,16*1024)
    cap(resource.RLIMIT_CPU,8)
    signal.signal(signal.SIGALRM,timeout)
    signal.setitimer(signal.ITIMER_REAL,10)
    root = Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).resolve().parent.parent
    tr,scales = get_inputs(root)
    raw = [[tuple(pt(tr[i*108+j*36+k*12:i*108+j*36+(k+1)*12])
                    for k in range(3)) for j in range(3)] for i in range(3)]
    rr = [[tuple(sc(x,w) for x in p) for p in row]
          for w,row in zip((1,2,10),raw,strict=True)]
    assert rr[0][0] == rr[1][0] == rr[2][0]
    delta = rr[0][0]
    assert profile(delta) == (11,2)
    d2 = delta[2]
    a,b,c = atT(delta,2)
    assert (a,b,c) == (19,30,12)
    disc = (b*b-4*a*c)%P
    assert disc == 35 and pow(disc,(P-1)//2,P) == P-1
    uu = [row[1] for row in rr]
    vv = [row[2] for row in rr]
    pairs = list(combinations(range(3),2))
    bad = []
    for i,j in pairs:
        E = ra(rm(uu[i],vv[j]),negate(rm(uu[j],vv[i])))
        assert profile(E)[0] <= 22 and dg(E) <= 4
        Q,R = (),E
        for s in (2,1,0):
            f = R[s+2] if len(R)>s+2 else ()
            c = ((),)*s+(f,) if f else ()
            Q = ra(rs(Q,d2),c)
            R = ra(rs(R,d2),negate(rm(delta,c)))
            assert dg(R) < s+2
        d = poly_power(d2,3)
        assert dg(R) <= 1 and profile(R)[0] <= 55
        assert rs(E,d) == ra(rm(delta,Q),R)
        if R:
            bad.append((dg(E),profile(E)[0],i,j,E))
            print("nondividing pair",i,j,"rem profile",profile(R),
                  "exact fraction-free remainder wires",tuple(wire(x) for x in R),flush=True)
            continue
        subqs = [pd(x,d) for x in Q]
        if any(rem for _,rem in subqs):
            print("GENERIC-DIVIDE only",i,j,"exact pseudo quotient wires",
                  tuple(wire(x) for x in Q),flush=True)
            continue
        quot = rt(a for a,_ in subqs)
        assert rm(delta,quot) == E and profile(quot)[0] <= 11 and dg(quot) <= 2
        print("FULL-POLYNOMIAL-DIVIDE",i,j,"exact quotient wires",tuple(wire(x) for x in quot),flush=True)
    if not bad:
        print("all three high minors share Delta generically; no high-minor scale cut",flush=True)
        return

    m,tdeg,i,j,E = sorted(bad,key=lambda z:z[:4])[0]
    assert 0 <= m <= 4 and E
    n = m+2
    mat = []
    for f,deg,cnt in ((delta,2,m),(E,m,2)):
        assert dg(f) == deg
        for i0 in range(cnt):
            mat.append(((),)*i0+f+((),)*(n-i0-len(f)))
    R = det(mat)
    assert R and dg(R) <= 11*m+2*tdeg <= 88

    q0 = (10,16,28,7,1)
    q2 = mul(mul((9,1),(14,1)),(45,23,1))
    t5 = pt((-5,1))
    z = mul(mul(q0,q2),t5)
    assert gcd(z,derivative(z)) == (1,)
    assert all(not pd(p[0],q0)[1] for row in rr for p in row)
    assert not pd(atr(E,0),q0)[1] and not pd(atr(delta,0),q0)[1]
    mult0 = 1
    # Verify the known candidate's two distinct roots here, without depending on its clock outcome.
    r0 = tuple(bytes.fromhex("22262108"))
    c1,c2 = pd(delta[1],q0)[1],pd(delta[2],q0)[1]
    assert c2 == tuple(bytes.fromhex("27182911")) and gcd(q0,c2) == gcd(q0,r0) == (1,)
    assert pd(add(c1,mul(r0,c2)),q0)[1] == ()
    ep = ()
    for x in reversed(E):
        ep = pd(add(mul(ep,r0),x),q0)[1]
    if not ep:
        mult0 = 2
    assert not pd(atr(delta,2),q2)[1] and not pd(atr(rder(delta),2),q2)[1]
    assert not pd(atr(E,2),q2)[1] and not pd(atr(rder(E),2),q2)[1]
    assert atT(delta,5) == (29,14,4)
    assert all(at(atT(delta,5),r) == at(atT(E,5),r) == 0 for r in (1,19))
    divisor = mul(mul(poly_power(q0,mult0),poly_power(q2,2)),poly_power(t5,2))
    red = exact(R,divisor)
    H = monic(red)
    support = (1,)
    degrees = []
    for p in scales:
        k = gcd(H,pd(p,H)[1])
        support = exact(mul(support,k),gcd(support,k))
        degrees.append(dg(k))
    assert gcd(support,derivative(support)) == (1,) and not pd(H,support)[1]
    exknown = gcd(support,z)
    support = exact(support,exknown)
    assert gcd(support,z) == (1,)
    print("one fixed projection pair",i,j,"actual r degrees",2,m,"raw degree",dg(R),
          "verified fixed factor orders",mult0,2,2,"deflated degree",dg(red),
          "literal deflated wire",wire(H),flush=True)
    print("admitted scale intersections",tuple(degrees),"known-scale part",wire(exknown),
          "other scale support",wire(support),"degree",dg(support),flush=True)
    if support == (1,):
        print("EMPTY Delta-drop outside the three separately treated scale sets; no other claim",flush=True)
    else:
        print("OPEN residual necessary Delta-drop scales only; r and clock guards remain",flush=True)

if __name__ == "__main__":
    main()
