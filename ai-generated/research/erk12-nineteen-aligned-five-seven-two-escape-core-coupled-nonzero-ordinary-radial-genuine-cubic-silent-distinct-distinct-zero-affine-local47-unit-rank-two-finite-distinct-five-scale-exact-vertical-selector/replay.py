"""One exact reciprocal vertical classification on the pinned degree-five bound."""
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
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-reciprocal-projection",
        "a6ba49022170e2766e835d19b923273821392da08eda71a2b0f272b46b663460"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-ratio-minus-one-norm-selector",
        "fc5ec197341d911c50b17085e402d1994ae109c7ece3950662922eec5e8716c8"
    ]
]
RECEIPTS = [
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-ratio-minus-one-norm-selector/receipt.txt",
        "90401c0cc990101adfc3c861488afd06f43d906622edf9dd92977309ca1a7605"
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

def inputs(root):
    for slug,h in PINS:
        d = root/slug
        for line in checked(d/"SHA256SUMS",h).decode("ascii").splitlines():
            h,n = line.split("  ",1)
            assert Path(n).name == n
            checked(d/n,h)
    w,tri = (checked(root/n,h).decode("ascii").splitlines() for n,h in RECEIPTS)
    assert len(w) == 5
    assert w[-1] == "OPEN s=-1 candidate scales and admitted vertical upper bound only; no scale dropped"
    andeg = re.fullmatch(r"monic-reverse multiplication-norm degree 98 wire ([0-9a-f]+)",w[1])
    assert andeg and len(bytes.fromhex(andeg[1])) == 99
    assert w[2] == "exact padded Sylvester scalar "+str(pow(32,12,P))+" global nonidentity proved"
    m = re.fullmatch(r"admitted intersections \([0-9, ]+\) union degree 5 wire ([0-9a-f]+) "
                     r"base-scale subfactor ([0-9a-f]+)",w[3])
    assert m and m.groups() == ("260b0a002901","1e202a2e01")
    bound = tuple(bytes.fromhex(m[1]))
    q0 = (10,16,28,7,1)
    q2 = mul(mul((9,1),(14,1)),(45,23,1))
    assert q2 == tuple(bytes.fromhex(m[2])) and gcd(q0,q2) == (1,)
    assert bound == mul(pt((-5,1)),q2)
    assert dg(bound) == 5 and bound[-1] == 1 and gcd(bound,derivative(bound)) == (1,)
    assert tri[-1] == "READY guarded triangular preprocessing only "+LEDGER
    rec = [s for s in tri if s.startswith(("BASE ","TRIPLES ","TRI "))]
    assert len(rec) == 7
    assert sha256("".join(s+"\n" for s in rec).encode("ascii")).hexdigest() == LEDGER
    tag,t = rec[1].split()
    tr = bytes.fromhex(t)
    assert tag == "TRIPLES" and len(tr) == 324 and all(x < P for x in tr)
    return bound,q0,q2,tr

def main():
    assert __debug__ and len(sys.argv) <= 2
    cap(resource.RLIMIT_AS,128*1024**2)
    cap(resource.RLIMIT_CPU,18)
    cap(resource.RLIMIT_FSIZE,16*1024)
    signal.signal(signal.SIGALRM,timeout)
    signal.setitimer(signal.ITIMER_REAL,20)
    root = Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).resolve().parent.parent
    J,q0,q2,tr = inputs(root)

    def rows(a):
        a0,a1,a2 = a
        f2 = add(add(a0,sc(a1,2)),sc(a2,4))
        x,y = exact(a0,q0),exact(f2,q2)
        assert dg(x) <= 7 and dg(y) <= 7 and dg(a2) <= 11
        assert a0 == mul(x,q0)
        assert a1 == sub(sc(sub(mul(y,q2),mul(x,q0)),pow(2,-1,P)),sc(a2,2))
        return x,y,a2

    raw = [[tuple(pt(tr[i*108+j*36+k*12:i*108+j*36+(k+1)*12])
                    for k in range(3)) for j in range(3)] for i in range(3)]
    rr = [[rows(tuple(sc(x,w) for x in r)) for r in block]
          for w,block in zip((1,2,10),raw,strict=True)]
    assert rr[0][0] == rr[1][0] == rr[2][0]
    # All diagonal/base divisions above precede mod J. A has zero divisors.
    ru = [[tuple(pd(a,J)[1] for a in triple) for triple in row] for row in rr]

    # A-polynomials are canonical representatives with T degree <5.
    # U-polynomials map Laurent u-exponents to these nonzero coefficients.
    # V-polynomials are ascending v tuples of U-polynomials.
    def am(a,b):
        if not a or not b:
            return ()
        if len(a) == 1:
            return sc(b,a[0])
        if len(b) == 1:
            return sc(a,b[0])
        return pd(mul(a,b),J)[1]

    def uadd(a,b):
        v = a.copy()
        for j,y in b.items():
            z = add(v.get(j,()),y)
            if z:
                v[j] = z
            else:
                v.pop(j,None)
        return v

    def uscale(a,k):
        return {j:z for j,y in a.items() if (z := sc(y,k))}

    def ushift(a,k):
        return {j+k:y for j,y in a.items()}

    def umul(a,b):
        v = {}
        for i,x in a.items():
            for j,y in b.items():
                k = i+j
                z = add(v.get(k,()),am(x,y))
                if z:
                    v[k] = z
                else:
                    v.pop(k,None)
        return v

    def lift(p):
        return {i:(x,) for i,x in enumerate(p) if x}

    def vt(a):
        a = list(a)
        while a and not a[-1]:
            a.pop()
        return tuple(a)

    def va(a,b):
        return vt(uadd(a[i] if i < len(a) else {},b[i] if i < len(b) else {})
                  for i in range(max(len(a),len(b))))

    def vs(a,k):
        return vt(uscale(x,k) for x in a)

    def vm(a,b):
        if not a or not b:
            return ()
        out = [{} for _ in range(len(a)+len(b)-1)]
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                if x and y:
                    out[i+j] = uadd(out[i+j],umul(x,y))
        return vt(out)

    def vd(a,b):
        # b is monic in v. No inverse except the explicit Laurent unit below.
        assert b and b[-1] == {0:(1,)}
        if len(a) < len(b):
            return (),a
        d = len(b)-1
        x = list(a)
        q = [{} for _ in range(len(a)-d)]
        for i in reversed(range(len(q))):
            q[i] = x[i+d]
            if q[i]:
                for j,y in enumerate(b):
                    x[i+j] = uadd(x[i+j],uscale(umul(q[i],y),-1))
        assert not any(x[d:])
        q,r = vt(q),vt(x[:d])
        assert a == va(vm(q,b),r)
        return q,r

    D = sc(pt((-1,20,-120,300,-330,132)),pow(132,-1,P))
    assert D == (21,3,29,45,21,1)
    C = (lift((0,0,6)),lift(pt((0,-15))),lift((10,)))
    vu = (lift(pt((0,-1))),{0:(1,)})
    L = []
    for j in range(5):
        lam = ()
        for k in range(j+1,6):
            h = k-j-1
            term = (0,)*(4-h)+power(pt((-1,1)),h)
            lam = add(lam,sc(term,D[k]))
        assert dg(lam) <= 4
        cu = vm(C,(lift(lam),))
        uv = ({},lift((0,1)))
        cv = vm(uv,vt({0:(x,)} if x else {} for x in lam))
        quotient,rem = vd(va(cu,vs(cv,-1)),vu)
        assert not rem
        L.append(vs(quotient,-1))
    assert all(dg(z) <= 4 and all(0 <= i and i+j <= 5 for j,c in enumerate(z) for i in c)
               for z in L)
    # Leading read: [C*u^4-u*v^5]/(u-v) from the original L4 scaling.
    assert L[4] == tuple(lift((0,)*(5-j)+pc(c)) for j,c in enumerate((6,-9,1,1,1)))
    assert all(len(x) == 1 for z in L for y in z for x in y.values())
    a,b1,b2,b3,b4 = L
    m = (va(a,vs(b4,-D[1])),b1,b2)

    def prod(c,L):
        return vt({i:sc(c,x[0]) for i,x in y.items() if c and x[0]} for y in L)

    M = [[va(va(prod(d,h),vs(prod(u,b3),-1)),vs(prod(v,b4),-1))
          for d,u,v in zip(*block,strict=True)]
         for h,block in zip(m,ru,strict=True)]
    Q = ()
    for ix in permutations(range(3)):
        sign = -1 if sum(ix[i]>ix[j] for i in range(3) for j in range(i+1,3))%2 else 1
        term = ({0:(1,)},)
        for i in range(3):
            term = vm(term,M[i][ix[i]])
        Q = va(Q,vs(term,sign))
    assert dg(Q) <= 12 and all(i >= 0 and i+j <= 15 for j,b in enumerate(Q) for i in b)

    rev = D[::-1]
    assert rev[0] == 1 and rev[-1] == D[0]
    # H(u,v)=u² [G(v)-G(u)]/(v-u) -5(2v-u)G(u).
    H = [lift((0,0)+rev[j+1:]) for j in range(5)]
    H[0] = uadd(H[0],lift((0,)+sc(rev,5)))
    H[1] = uadd(H[1],lift(sc(rev,-10)))
    assert H[-1] == {2:(D[0],)}
    assert all(0 <= i and i+j <= 6 for j,b in enumerate(H) for i in b)
    E = tuple(uscale(ushift(e,-2),pow(D[0],-1,P)) for e in H)
    assert E[-1] == {0:(1,)}
    assert tuple(uscale(ushift(e,2),D[0]) for e in E) == tuple(H)

    cols = []
    for i in range(4):
        shifted = ({},)*i+Q if Q else ()
        _,rem = vd(shifted,E)
        assert len(rem) <= 4
        assert all(-24 <= k <= 18-j for j,x in enumerate(rem) for k in x)
        cols.append(rem+({},)*(4-len(rem)))
    mat = tuple(zip(*cols,strict=True))

    def minor(i,j,k,l):
        return uadd(umul(mat[i][k],mat[j][l]),uscale(umul(mat[i][l],mat[j][k]),-1))

    out = {}
    for k,l in combinations(range(4),2):
        a,b = (i for i in range(4) if i not in (k,l))
        term = umul(minor(0,1,k,l),minor(2,3,a,b))
        out = uadd(out,uscale(term,(-1)**(k+l+1)))
    S = uscale(ushift(out,24),pow(D[0],12,P))
    assert all(0 <= u <= 84 and dg(x) <= 4 for u,x in S.items())

    V = J
    for j in range(85):
        V = gcd(V,S.get(j,()))
    assert V and V[-1] == 1
    assert all(not pd(x,V)[1] for x in S.values())
    comp = exact(J,V)
    assert gcd(V,comp) == (1,)
    fixed = b"".join(bytes(S.get(j,())).ljust(5,b"\0") for j in range(85))
    assert len(fixed) == 425
    print("fixed admitted bounds",wire(J),"base",wire(q2),"coefficient dimension",5,flush=True)
    print("restricted padded resultant degree",max(S,default=-1),"nonzero coefficient count",len(S),
          "wire",fixed.hex(),flush=True)
    print("vertical exact degree",dg(V),"wire",wire(V),
          "nonvertical complement",wire(comp),"base vertical",wire(gcd(V,q2)),flush=True)
    if V == (1,):
        print("EMPTY admitted vertical scale set; nonvertical physical support still open",flush=True)
    else:
        print("OPEN listed admitted vertical scales and nonvertical physical support",flush=True)

if __name__ == "__main__":
    main()
