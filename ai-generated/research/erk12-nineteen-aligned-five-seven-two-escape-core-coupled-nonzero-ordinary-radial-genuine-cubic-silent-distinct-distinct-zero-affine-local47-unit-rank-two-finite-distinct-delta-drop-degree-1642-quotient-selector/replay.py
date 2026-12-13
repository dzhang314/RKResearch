"""Held exact divided Bezout projection on the one degree-1642 TRI T block."""
from ast import literal_eval
from hashlib import sha256
from itertools import permutations
import os
from pathlib import Path
import resource
import signal
import sys

P = 47
LEDGER = "96f46b18a7543b1a0f7b12c96cb532f03f1619ea29844a2f45aa6688ff3ae0e3"
PINS = [
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-delta-drop-homogeneous-pencil-scale-cap-544",
        "fe418f267d398d1cafaed21de7a9df777bc401f6ff2aef1af0a56777f86c6017"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-delta-drop-j3-t5-dual-witness-selector",
        "e89ec4ddfe2e51dae61a2df44f365a44f86642acbd31865664771b8d3d8b5d06"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-delta-drop-high-minor-remainder-selector",
        "8c2d0f9fa7fa17c3a7c81bf7bd853139abc8c9042145225394601998100dc5d8"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-canonical-scale-envelope-and-rank-zero-from-receipts",
        "972d55e1d11b11959c32a2b692dabacb139350f4b341b8f4400d12c4945a0049"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-delta-drop-degree-five-quotient-selector",
        "c4763e7d7e291acacc714f04ecb83df5bab9e9c9766a045bec16b35a86a890ae"
    ]
]
RECEIPTS = [
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-guarded-rank-zero-triangular-preprocessing/receipt.txt",
        "c6e36f2517137b9b4a8c2475cae232faeea52dbea825667146a67fe3de6ed90e"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-delta-drop-high-minor-remainder-selector/receipt.txt",
        "eb8ff93cd37c5cd380653418600be15c2b00c8a126e1d75b6a2aa519187b9774"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-delta-drop-j3-t5-dual-witness-selector/receipt.txt",
        "e7e0e4985b5adb6829f4fb6d61fb9131665c53710a6120221193ea1ab0a2e327"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-delta-drop-degree-five-quotient-selector/receipt.txt",
        "00b0812c4f554ece91494b61b6fa31292f36d9d6ed5d85723f4d29e2e334123c"
    ]
]
incoming = 0
_KEEP = []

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

def main():
    assert __debug__ and len(sys.argv) <= 2
    cap(resource.RLIMIT_AS,1024**3)
    cap(resource.RLIMIT_FSIZE,16*1024)
    cap(resource.RLIMIT_CPU,40)
    signal.signal(signal.SIGALRM,timeout)
    signal.setitimer(signal.ITIMER_REAL,45)
    root = Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).resolve().parent.parent
    for d,h in PINS:
        folder = root/d
        for line in checked(folder/"SHA256SUMS",h).decode("ascii").splitlines():
            h,n = line.split("  ",1)
            assert Path(n).name == n
            checked(folder/n,h)
    tri,quo_receipt,wit,small = (checked(root/n,h).decode("ascii").splitlines() for n,h in RECEIPTS)
    assert small[1].startswith("holdout T=5 G' at r=1/19 (28, 34) N_off 18")
    assert "literal coefficient oracle multiplications 2553" in small[1]
    assert small[-1] == "EMPTY restricted degree-five block by genuine divided projection"
    assert wit[-1] == "nonzero projection witness at both T=5 Delta roots; no scale projection built"
    assert quo_receipt[-1] == "all three high minors share Delta generically; no high-minor scale cut"
    assert tri[-1] == "READY guarded triangular preprocessing only "+LEDGER
    rec = [s for s in tri if s.startswith(("BASE ","TRIPLES ","TRI "))]
    assert len(rec) == 7
    assert sha256("".join(s+"\n" for s in rec).encode("ascii")).hexdigest() == LEDGER
    tag,a = rec[1].split()
    tr = bytes.fromhex(a)
    assert tag == "TRIPLES" and len(tr) == 324 and all(x < P for x in tr)
    block = [s.split() for s in rec if s.startswith("TRI 1642 1 ")]
    assert len(block) == 1 and block[0][:3] == ["TRI","1642","1"]
    qb = bytes.fromhex(block[0][3])
    assert len(qb) == 1643 and all(v < P for v in qb) and qb[-1] == 1
    assert sha256(qb).hexdigest() == "3143266d4a6253dde9d384409dc9032e488e834cdf4ce8220432660df228ddc9"

    from flint import fmpz_mod_poly_ctx
    C = fmpz_mod_poly_ctx(P)
    z,o,T = C([0]),C([1]),C([0,1])
    _KEEP.extend((C,z,o,T))

    def poly(a):
        return C(list(a))

    def wire(a):
        return bytes(int(c)%P for c in a.coeffs()).hex() if not a.is_zero() else "-"

    def exact(a,b):
        assert not b.is_zero()
        c,r = divmod(a,b)
        assert r.is_zero() and c*b == a
        return c

    def liftwire(s):
        a = list(bytes.fromhex(s))
        assert a and all(x < P for x in a) and a[-1]
        return C(a)

    def rt(a):
        a = list(a)
        while a and a[-1].is_zero():
            a.pop()
        return tuple(a)

    def ra(a,b):
        return rt((a[i] if i < len(a) else z)+(b[i] if i < len(b) else z)
                  for i in range(max(len(a),len(b))))

    def rm(a,b):
        if not a or not b:
            return ()
        q = [z]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                q[i+j] = q[i+j]+x*y
        return rt(q)

    raw = [[tuple(poly(tr[i*108+j*36+k*12:i*108+j*36+(k+1)*12]) for k in range(3))
            for j in range(3)] for i in range(3)]
    rr = [[tuple(x*w for x in a) for a in row] for w,row in zip((1,2,10),raw,strict=True)]
    assert rr[0][0] == rr[1][0] == rr[2][0]
    Delta = rr[0][0]
    U = tuple(s[1] for s in rr)
    V = tuple(s[2] for s in rr)
    W = {0:()}
    pairs = ((0,1),(0,2),(1,2))
    assert len(quo_receipt) == 4
    for ln,(i,j) in zip(quo_receipt[:3],pairs,strict=True):
        prefix = f"FULL-POLYNOMIAL-DIVIDE {i} {j} exact quotient wires "
        assert ln.startswith(prefix)
        a = literal_eval(ln.removeprefix(prefix))
        assert len(a)==3
        w = tuple(liftwire(s) for s in a)
        assert all(x.degree() <= 11 for x in w)
        e = ra(rm(U[i],V[j]),tuple(-x for x in rm(U[j],V[i])))
        assert rm(Delta,w) == e
        if i == 0:
            W[j] = w
    q0 = C([10,16,28,7,1])
    q2 = (T+9)*(T+14)*C([45,23,1])
    q5 = T-5
    admitted = liftwire(block[0][3])
    assert admitted.degree() == 1642 and admitted.is_monic()
    assert admitted.gcd(admitted.derivative()).is_one()
    known = admitted.gcd(q0*q2*q5)
    a = exact(admitted,known)
    assert a.gcd(known).is_one()
    def show(q):
        return wire(q) if q.degree()<=24 else ("sha256:"+sha256(bytes.fromhex(wire(q))).hexdigest())

    print("one fixed TRI T block degree 1642",show(admitted),"restricted known scales",wire(known),
          "remaining degree",a.degree(),flush=True)

    def evaluator(modulus,mode):
        assert modulus.is_monic() and 1 <= modulus.degree() <= 1642
        cnt = {"E_mul":0,"T_mul":0}

        def am(a,b):
            cnt["T_mul"] += 1
            return a*b % modulus

        def inv(a):
            a %= modulus
            assert not a.is_zero()
            u,v,x,y = modulus,a,z,o
            while not v.is_zero():
                q,r = divmod(u,v)
                u,v,x,y = v,r,y,x-q*y
            assert u.degree()==0 and int(u[0])!=0
            out = x*pow(int(u[0]),-1,P) % modulus
            assert am(a,out)==o
            return out

        d0,d1,d2 = (p%modulus for p in Delta)
        Z = (z,z)
        I = (o,z)
        if mode == "quadratic":
            iv = inv(d2)
            m1,m0 = am(d1,iv),am(d0,iv)
            rx = (z,o)
        else:
            assert mode == "linear" and d2.is_zero()
            m1=m0=z
            rx = (-am(d0,inv(d1))%modulus,z)
            assert (am(d1,rx[0])+d0).is_zero()

        def ez(a):
            return a[0].is_zero() and a[1].is_zero()

        def ea(a,b):
            return a[0]+b[0],a[1]+b[1]

        def es(a,c):
            return a[0]*c,a[1]*c

        def en(a):
            return es(a,-1)

        def em(a,b):
            cnt["E_mul"] += 1
            v = am(a[1],b[1])
            return am(a[0],b[0])-am(m0,v),am(a[0],b[1])+am(a[1],b[0])-am(m1,v)

        def read(f):
            u = Z
            for x in reversed(f):
                u = ea(em(u,rx),(x%modulus,z))
            return u

        U0,U1,U2 = tuple(map(read,U))
        V0 = read(V[0])
        W1,W2 = read(W[1]),read(W[2])
        assert ez(read(Delta))

        def bt(a):
            a = list(a)
            while a and ez(a[-1]):
                a.pop()
            return tuple(a)

        def ba(a,b):
            return bt(ea(a[i] if i<len(a) else Z,b[i] if i<len(b) else Z)
                      for i in range(max(len(a),len(b))))

        def bs(a,k):
            return bt(es(x,k) for x in a)

        def bm(a,b):
            if not a or not b:
                return ()
            c = [Z]*(len(a)+len(b)-1)
            for i,x in enumerate(a):
                for j,y in enumerate(b):
                    if not ez(x) and not ez(y):
                        c[i+j] = ea(c[i+j],em(x,y))
            return bt(c)

        def sumv(*args):
            out = ()
            for p in args:
                out = ba(out,p)
            return out

        sig = bt((U0,))
        tau = bt((en(V0),))
        p = bt((W2,U2))
        j = bt((W1,U1))
        k = bt((es(U0,3),U0))
        # D=(21,3,29,45,21,1); these are the universally divided cubic formulas.
        ap = sumv(bs(tau,-21),bs(p,-1),bs(sig,45))
        bp = sumv(bs(sig,29),bs(j,-1),bs(p,-21))
        gp = sumv(bs(sig,3),bs(k,-1),bs(j,-21))
        cp = sumv(bs(p,45),bs(j,21),bs(tau,-29),k,bs(sig,-3))
        A = ba(bm(tau,tau),bm(sig,ap))
        B = ba(bm(tau,p),bm(sig,bp))
        ff = sumv(bs(bm(bm(p,tau),bp),2),bm(sig,bm(bp,bp)),bm(A,cp),bs(bm(ap,bm(p,p)),-1))
        gg = sumv(bs(bm(bm(j,tau),gp),2),bm(sig,bm(gp,gp)),bm(ap,ba(bm(p,k),bs(bm(j,j),-1))),
                  bm(A,ba(bs(j,29),bs(p,-3))),bs(bm(bm(bp,tau),k),-1),
                  bs(bm(B,ba(bs(sig,21),bs(k,-21))),-1))
        assert len(ff) <= 4 and len(gg) <= 4
        f,g = ff+(Z,)*(4-len(ff)),gg+(Z,)*(4-len(gg))
        f3 = em(U2,U2)
        g3 = ea(em(U1,U1),en(em(U2,U0)))
        assert f[3] == em(U2,f3) and g[3] == em(U2,g3)

        def cij(i,j):
            return ea(em(f[i],g[j]),en(em(g[i],f[j])))

        def cdiv(j):
            return ea(em(f3,g[j]),en(em(g3,f[j])))

        d10,d20,d30,d21,d31,c30,c31,c32 = (
            cij(1,0),cij(2,0),cij(3,0),cij(2,1),cij(3,1),
            cdiv(0),cdiv(1),cdiv(2),
        )
        divbez = ((d10,d20,c30),(d20,ea(d21,d30),c31),(d30,d31,c32))

        def det(a):
            n = len(a)
            assert n == 3 and all(len(row)==n for row in a)
            out = Z
            for ix in permutations(range(n)):
                t = I
                for i in range(n):
                    if ez(a[i][ix[i]]):
                        t=Z
                        break
                    t = em(t,a[i][ix[i]])
                if sum(ix[i]>ix[j] for i in range(n) for j in range(i+1,n))%2:
                    t = en(t)
                out = ea(out,t)
            return out

        G = en(det(divbez))
        if mode == "quadratic":
            norm = (am(G[0],G[0])-am(m1,am(G[0],G[1]))+am(m0,am(G[1],G[1]))) % modulus
        else:
            assert G[1].is_zero()
            norm = G[0]
        assert cnt["E_mul"] <= 500 and cnt["T_mul"] <= 3006
        return G,norm,cnt

    d0,d1,d2 = Delta
    drop2 = a.gcd(d2)
    good = exact(a,drop2)
    drop1 = drop2.gcd(d1)
    linear = exact(drop2,drop1)
    zero = drop1.gcd(d0)
    empty = exact(drop1,zero)
    assert good*linear*zero*empty == a
    assert good.gcd(d2).is_one() and linear.gcd(d1).is_one() and empty.gcd(d0).is_one()
    print("Delta branch (quadratic,linear,nonzero constant,identically zero)",
          tuple((p.degree(),show(p)) for p in (good,linear,empty,zero)),flush=True)
    support = zero
    for mode,modulus in (("quadratic",good),("linear",linear)):
        if modulus.is_one():
            continue
        G,n,counts = evaluator(modulus,mode)
        h = modulus.gcd(n)
        assert h.is_monic() and (a%h).is_zero() and support.gcd(h).is_one()
        support = support*h
        print("fixed block",mode,"modulus degree",modulus.degree(),show(modulus),
              "necessary support degree",h.degree(),"fast arithmetic",counts,flush=True)
    assert (a%support).is_zero() and support.gcd(known).is_one() and support.degree() <= 544
    print("fixed block final necessary Delta-drop scale support",wire(support),"degree",support.degree(),
          "other TRI/DELTA/H13 blocks not evaluated",flush=True)
    if support.is_one():
        print("EMPTY restricted degree-1642 block by genuine divided projection",flush=True)
    else:
        print("OPEN restricted scale support; no physical lifts inferred",flush=True)

if __name__ == "__main__":
    main()
    sys.stdout.flush()
    sys.stderr.flush()
    os._exit(0)
