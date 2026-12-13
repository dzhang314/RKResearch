"""Held single-orbit line-support test using only three archived receipts."""
from ast import literal_eval
import gc
from hashlib import sha256
from itertools import combinations,permutations
from math import isqrt
import os
from pathlib import Path
import re
import resource
import signal
import sys

P, LIMIT = 47, 44
LEDGER = "96f46b18a7543b1a0f7b12c96cb532f03f1619ea29844a2f45aa6688ff3ae0e3"
PINS = [
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-canonical-scale-envelope-and-rank-zero-from-receipts",
        "972d55e1d11b11959c32a2b692dabacb139350f4b341b8f4400d12c4945a0049"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-marker-nonzero-rank-fixed-lines",
        "5ed693646cf04454676b25a36589d07d85b88c3abc15ffe2bb684c1a9880457a"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-marker-rank-one-midpoint-triples-selector",
        "ce390c1016be31c3bad2f22eb1d8dbfbc4be96e97faecfe51a23904ea9c40c00"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-guarded-rank-zero-triangular-preprocessing",
        "43d30e72169ff80a5be6d9e07dc14257f357de6c7b06856ae967be466169b26c"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-both-poles-rank-zero-delta-support-selector",
        "2695f87b3c64bc78f1a3bc12ea9f9a5a4c4176b5490464b5778a5e39c32c811d"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-rank-zero-fixed-degree-thirteen-transverse-pilot",
        "7314978959227025ff22e6d06dcd8f02eb6ba2d158110438429e25fc7197c3fd"
    ]
]
RECEIPTS = {
    "tri": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-guarded-rank-zero-triangular-preprocessing/receipt.txt",
        "c6e36f2517137b9b4a8c2475cae232faeea52dbea825667146a67fe3de6ed90e"
    ],
    "dz": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-both-poles-rank-zero-delta-support-selector/receipt.txt",
        "774015551f76e1e54518699285b640cf72e869437dc7e382bbd949c0340925c3"
    ],
    "site": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-rank-zero-fixed-degree-thirteen-transverse-pilot/receipt.txt",
        "21e2aa96e4cf47f74bb6f8f0d6d1d4b9aa3296ab51f4a08925e2f8dc24825998"
    ]
}
EXPECTED_BLOCKS = ((1642,1),(5,2),(12,3),(4,4),(1,5))
seen_bytes = 0
out_bytes = 0
_KEEP = []

def say(*args):
    global out_bytes
    line = " ".join(map(str,args))+"\n"
    out_bytes += len(line.encode("ascii"))
    if out_bytes > 32*1024:
        raise SystemExit("OPEN stdout cap")
    print(line,end="",flush=True)

def timeout(_sig,_frame):
    raise SystemExit("OPEN time cap")

def cap(kind,maxvalue):
    _,old = resource.getrlimit(kind)
    if old != resource.RLIM_INFINITY:
        maxvalue = min(maxvalue,old)
    resource.setrlimit(kind,(maxvalue,maxvalue))

def checked(path,digest):
    b = path.read_bytes()
    assert sha256(b).hexdigest() == digest,path
    return b

def dec(s,k):
    x = bytes.fromhex(s)
    assert len(x) == k and all(c < P for c in x)
    return x

def main():
    assert __debug__ and len(sys.argv) <= 2
    cap(resource.RLIMIT_AS,1024**3)
    cap(resource.RLIMIT_FSIZE,64*1024)
    signal.signal(signal.SIGALRM,timeout)
    signal.setitimer(signal.ITIMER_REAL,20)
    base = Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).resolve().parent.parent
    for slug,digest in PINS:
        d = base/slug
        for row in checked(d/"SHA256SUMS",digest).decode().splitlines():
            hs,n = row.split("  ",1)
            checked(d/n,hs)
    obs = {k:checked(base/n,d).decode("ascii").splitlines() for k,(n,d) in RECEIPTS.items()}
    tri = obs["tri"]
    assert tri[-1] == "READY guarded triangular preprocessing only "+LEDGER
    records = [s for s in tri if s.startswith(("BASE ","TRIPLES ","TRI "))]
    assert len(records) == 7
    assert sha256(("".join(s+"\n" for s in records)).encode("ascii")).hexdigest() == LEDGER
    tag,raw = records[1].split()
    assert tag == "TRIPLES"
    triples = dec(raw,324)
    data = []
    for row,(n,m) in zip(records[2:],EXPECTED_BLOCKS,strict=True):
        tag,nn,mm,q,j = row.split()
        assert tag == "TRI" and (int(nn),int(mm)) == (n,m)
        q,j = dec(q,n+1),dec(j,n*m)
        assert q[-1] == 1
        data.append(("TRI"+str(m),q,[j[i*n:(i+1)*n] for i in range(m)]+[b"\x01"]))
    assert sum(len(q)-1 for _,q,_ in data) == 1664
    drows = [s for s in obs["dz"] if s.startswith("OPEN-factor ")]
    assert len(drows) == 5 and sum(int(s.split()[1]) for s in drows) == 9
    for i,row in enumerate(drows):
        _,nn,mm,q,j = row.split()
        n,m = int(nn),int(mm)
        assert 1 <= n <= 4 and m == 1
        q,j = dec(q,n+1),dec(j,n*(m+1))
        assert q[-1] == 1 and j[n:] == bytes([1]+[0]*(n-1))
        data.append(("DELTA"+str(i+1),q,[j[:n],b"\x01"]))
    mm = re.match(r"one pinned scale/r pair (\([^()]+\)) (\([^()]+\)) canonical F=0,",obs["site"][0])
    assert mm and "canonical M row-major exact residue coordinates "+str(((),)*12) in obs["site"]
    h13,r13 = (literal_eval(s) for s in mm.groups())
    assert len(h13) == 14 and h13[-1] == 1 and len(r13) == 13
    assert all(type(x) is int and 0 <= x < P for x in h13+r13)
    data.append(("H13",bytes(h13),[bytes(-x%P for x in r13),b"\x01"]))

    from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
    # Only the orbit Z^2+8 Z+34 is enabled. No other marker or field input.
    Hmark = fmpz_mod_poly_ctx(P)([34,8,1])
    assert Hmark.is_monic() and Hmark.is_irreducible()
    K = fq_default_ctx(modulus=Hmark,var="a",fq_type="FQ_NMOD")
    S = fq_default_poly_ctx(K)
    z,o,T = S([K(0)]),S([K(1)]),S([K(0),K(1)])
    a = K.gen()
    assert a*a+8*a+34 == K(0)
    _KEEP.append((Hmark,K,S,z,o,T,a))

    def const(x):
        return S([K(x)]) if isinstance(x,int) else S([x])

    def pack_k(x):
        y = bytes(int(v)%P for v in x.to_list())
        assert len(y) <= 2
        return y.ljust(2,b"\x00")

    def pack(p,width=None):
        y = b"".join(pack_k(x) for x in p.coeffs())
        if width is not None:
            assert len(y) <= 2*width
            y = y.ljust(2*width,b"\x00")
        return y

    def quo(u,v):
        q,r = divmod(u,v)
        assert r.is_zero() and q*v == u
        return q

    def power(a,n,m):
        a,b = a%m,o
        while n:
            if n%2:
                b = b*a%m
            n //= 2
            if n:
                a = a*a%m
        return b

    def stream(buf,m):
        global seen_bytes
        assert 1 <= m.degree() <= LIMIT
        seen_bytes += len(buf)
        if seen_bytes > 8192:
            raise SystemExit("OPEN coefficient stream cap")
        u,w = z,T%m
        for c in reversed(buf):
            u = (w*u+const(c))%m
        return u

    def det(matrix):
        n = len(matrix)
        assert 1 <= n <= 4 and all(len(row) == n for row in matrix)
        ans = z
        for q in permutations(range(n)):
            odd = sum(q[i]>q[j] for i in range(n) for j in range(i+1,n))%2
            u = o
            for i in range(n):
                u = u*matrix[i][q[i]]
            ans = ans-u if odd else ans+u
        return ans

    # T merely acts as the polynomial indeterminate for this fixed marker division.
    D = S([K(c*pow(132,-1,P)%P) for c in [-1,20,-120,300,-330,132]])
    ell = quo(D,T-const(a))
    assert ell.degree() == 4 and ell.is_monic()
    b1,b2,b3,b4 = tuple(ell[j] for j in range(1,5))
    aa = ell[0]-D[1]*b4
    assert (aa,b1,b2,b3,b4) == (2*a+13,a+10,13*a+11,a+21,K(1))
    tr = [[[S([K(c) for c in triples[i*108+j*36+k*12:i*108+j*36+(k+1)*12]])
              for k in range(3)] for j in range(3)] for i in range(3)]
    assert all(tr[0][0][i] == const(2)*tr[1][0][i] == const(10)*tr[2][0][i] for i in range(3))
    lines = [[const(s)*d-const(b3)*u-const(b4)*v for d,u,v in zip(*block,strict=True)]
             for s,block in zip((aa,b1,b2),tr,strict=True)]
    assert all(all(p.degree() <= 11 for p in row) and len(row) == 3 for row in lines)

    def deg(row):
        return max((i for i,p in enumerate(row) if not p.is_zero()),default=-1)

    projections = [x[0] for x in lines if deg(x) == 0]
    cdet = det(lines)
    assert cdet.degree() <= 33
    if not cdet.is_zero():
        projections.append(cdet)
    logs = [cdet.degree()]
    for f,g in combinations(lines,2):
        m,n = deg(f),deg(g)
        if min(m,n) <= 0:
            continue
        mat = []
        for x,d,cnt in ((f,m,n),(g,n,m)):
            for i in range(cnt):
                row = [z]*(m+n)
                row[i:i+d+1] = x[:d+1]
                mat.append(row)
        u = det(mat)
        assert u.degree() <= 11*(m+n) <= LIMIT
        logs.append(u.degree())
        if not u.is_zero():
            projections.append(u)
    say("plus orbit five reads",tuple(pack_k(x).hex() for x in (aa,b1,b2,b3,b4)),
        "projection degrees",tuple(logs))
    if not projections:
        say("OPEN no nonzero bounded line projection; scale scan not attempted")
        return ("OPEN no projection",)
    H = projections[0].monic()
    for u in projections[1:]:
        H = H.gcd(u)
    assert H.is_monic() and H.degree() <= LIMIT
    before = H.degree()
    H = quo(H,H.gcd(H.derivative()))
    assert H.is_monic() and H.gcd(H.derivative()).is_one()
    keep = o
    fibers = []
    for name,scale,coeffs in data:
        if H.is_one():
            break
        d = H.gcd(stream(scale,H))
        if d.degree() <= 0:
            continue
        assert d.is_monic() and (H%d).is_zero()
        keep = keep*quo(d,d.gcd(keep))
        fibers.append((name,d,[stream(c,d) for c in coeffs]))
    assert keep.is_monic() and (H%keep).is_zero()
    say("line projection, squarefree and allowed scale degrees",before,H.degree(),keep.degree(),
        "intersections",tuple((s,q.degree()) for s,q,_ in fibers))
    assert keep.gcd(keep.derivative()).is_one()
    if keep.is_one():
        say("EMPTY plus marker orbit by canonical scale envelope")
        return ("EMPTY",0,0)

    lc,fac = keep.factor()
    assert lc == K(1)
    fac = sorted(fac,key=lambda item:(item[0].degree(),pack(item[0])))
    _KEEP.append((H,keep,fac,fibers))
    back = o

    def verify_field(f):
        n = f.degree()
        assert 1 <= n <= LIMIT and f.is_monic() and f.gcd(f.derivative()).is_one()
        # Rabin test over K=F_(47^2), including n=1 and a zero root of T.
        tx = T%f
        powers = [tx]
        for _ in range(n):
            powers.append(power(powers[-1],P*P,f))
        assert powers[-1] == tx
        for p in range(2,n+1):
            if n%p == 0 and all(p%d for d in range(2,isqrt(p)+1)):
                assert f.gcd(powers[n//p]-tx).is_one()

    for f,k in fac:
        assert int(k) == 1 and f.gcd(back).is_one()
        verify_field(f)
        back = back*f
    assert back == keep and sum(f.degree() for f,_ in fac) == keep.degree()

    def result(f):
        # All arithmetic below is in the certified field K[T]/f, including f linear.
        def inv(a):
            a = a%f
            assert not a.is_zero()
            u,v,b,c = f,a,z,o
            while not v.is_zero():
                q,w = divmod(u,v)
                u,v,b,c = v,w,c,b-q*c
            assert u.degree() == 0 and u[0] != K(0)
            j = b*const(K(1)/u[0])%f
            assert a*j%f == o
            return j

        def trim(a):
            a = list(a)
            while a and a[-1].is_zero():
                a.pop()
            return a

        def monic(a):
            a = trim(a)
            if not a:
                return a
            b = inv(a[-1])
            return [c*b%f for c in a]

        def div(a,b):
            a,b = trim(a),trim(b)
            assert b
            if len(a) < len(b):
                return [],a
            q = [z]*(len(a)-len(b)+1)
            b0 = inv(b[-1])
            for j in reversed(range(len(q))):
                q[j] = a[j+len(b)-1]*b0%f
                for i,c in enumerate(b):
                    a[j+i] = (a[j+i]-q[j]*c)%f
            assert all(x.is_zero() for x in a[len(b)-1:])
            return trim(q),trim(a[:len(b)-1])

        def multiply(a,b):
            if not a or not b:
                return []
            c = [z]*(len(a)+len(b)-1)
            for i,x in enumerate(a):
                for j,y in enumerate(b):
                    c[i+j] = (c[i+j]+x*y)%f
            return trim(c)

        def rgcd(a,b):
            while b:
                a,b = b,div(a,b)[1]
            return monic(a)

        eq = [trim(p%f for p in row) for row in lines]
        supports = [u for u in eq if u]
        if not supports:
            say("OPEN-vertical",f.degree(),pack(f).hex())
            return f.degree(),0,0
        R = monic(supports[0])
        for u in supports[1:]:
            R = rgcd(R,u)
        assert 1 <= len(R) <= 3 and all(not div(u,R)[1] for u in eq)
        derivative = trim((const(j)*R[j])%f for j in range(1,len(R)))
        c = rgcd(R,derivative)
        E,rem = div(R,c)
        assert not rem and multiply(E,c) == R
        assert rgcd(E,trim((const(j)*E[j])%f for j in range(1,len(E)))) == [o]
        first = len(E)-1
        for name,d,u in fibers:
            if not (d%f).is_zero():
                continue
            old = trim(c%f for c in u)
            assert old and old[-1] == o
            v = rgcd(E,old)
            S0,rem = div(E,v)
            assert not rem and multiply(S0,v) == E and rgcd(S0,old) == [o]
            E = S0
        assert E and E[-1] == o and all(not div(u,E)[1] for u in eq)
        last = len(E)-1
        if last:
            say("OPEN-pair-factor",f.degree(),last,pack(f).hex(),
                b"".join(pack(c,f.degree()) for c in E).hex())
        return 0,f.degree()*first,f.degree()*last

    vertical,initial,pairs = 0,0,0
    for f,_ in fac:
        a0,b0,c0 = result(f)
        vertical,initial,pairs = vertical+a0,initial+b0,pairs+c0
    assert 0 <= pairs <= initial <= 2*(keep.degree()-vertical)
    assert 0 <= vertical <= keep.degree()
    say("chosen marker geometric scales/vertical/pairs before and after same-pair subtraction",
        keep.degree(),vertical,initial,pairs)
    if pairs or vertical:
        say("OPEN chosen orbit necessary support only; no lift")
        return ("OPEN",vertical,pairs)
    say("EMPTY plus marker orbit by exact scale and same-pair tests")
    return ("EMPTY",0,0)

if __name__ == "__main__":
    gc.disable()
    outcome = main()
    assert type(outcome) is tuple and outcome[0] in ("EMPTY","OPEN","OPEN no projection")
    sys.stdout.flush()
    sys.stderr.flush()
    os._exit(0)
