"""Held single q0 geometric orbit, exact Delta-drop recovery and compensated inverse."""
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
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-finite-distinct-delta-drop-hasse-compensated-plane",
        "e670365f30683fe7d2319c5cb0d2a35b07bf4f477c0218e8974168cf217dbdd6"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-q2-vertical-inverse-pencil-selector",
        "94a183f4cab5b1fd1b2c078d330397a549fdd3fe043d897d96ac3a299de17cee"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-fixed-line-universal-base-locus",
        "2f0ae4ce2f588e94303a5be90401a5e01301861c7df58cfa6288ac0b1a4d1b88"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-five-scale-exact-vertical-selector",
        "d7a26d4f8a60964de0ce66a2344eee0509bebc54f07acba278669d3c8ba1d186"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-canonical-scale-envelope-and-rank-zero-from-receipts",
        "972d55e1d11b11959c32a2b692dabacb139350f4b341b8f4400d12c4945a0049"
    ]
]
RECEIPTS = [
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-fixed-line-universal-base-locus/OBSERVED.md",
        "7e74310965dbae3814107f001ba28f1ea5aee8470afadcc0ab012d88098db7f0"
    ],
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
    for d,h in PINS:
        folder = root/d
        for line in checked(folder/"SHA256SUMS",h).decode("ascii").splitlines():
            h,n = line.split("  ",1)
            assert Path(n).name == n
            checked(folder/n,h)
    base,w,tri = (checked(root/n,h).decode("ascii").splitlines() for n,h in RECEIPTS)
    assert any("All fourteen exact remainders are zero" in s for s in base)
    assert len(w) == 4 and w[2] == (
        "vertical exact degree 4 wire 1e202a2e01 nonvertical complement 2a01 base vertical 1e202a2e01"
    )
    J = (10,16,28,7,1)
    kt = dg(J)
    q2 = tuple(bytes.fromhex("1e202a2e01"))
    assert kt == 4 and J[-1] == 1 and gcd(J,derivative(J)) == gcd(J,q2) == (1,)

    def km(a,b):
        return pd(mul(a,b),J)[1]

    def kp(a,n):
        h = (1,)
        while n:
            if n&1:
                h = km(h,a)
            n >>= 1
            a = km(a,a)
        return h

    def ki(a):
        assert a
        h = kp(a,P**kt-2)
        assert km(a,h) == (1,)
        return h

    T = (0,1)
    assert kp(T,P**4) == T and gcd(J,sub(kp(T,P**2),T)) == (1,)
    assert tri[-1] == "READY guarded triangular preprocessing only "+LEDGER
    rec = [s for s in tri if s.startswith(("BASE ","TRIPLES ","TRI "))]
    assert len(rec) == 7
    assert sha256("".join(s+"\n" for s in rec).encode("ascii")).hexdigest() == LEDGER
    tag,u = rec[1].split()
    tr = bytes.fromhex(u)
    assert tag == "TRIPLES" and len(tr) == 324 and all(x < P for x in tr)
    raw = [[tuple(pt(tr[i*108+j*36+k*12:i*108+j*36+(k+1)*12])
                    for k in range(3)) for j in range(3)] for i in range(3)]
    rr = [[tuple(sc(x,w) for x in row) for row in block]
          for w,block in zip((1,2,10),raw,strict=True)]
    assert rr[0][0] == rr[1][0] == rr[2][0]
    vals = [[tuple(pd(f,J)[1] for f in p) for p in row] for row in rr]
    assert all(not p[0] for row in vals for p in row)
    c0,c1,c2 = vals[0][0]
    assert not c0
    print("fixed q0 field",wire(J),"Delta r1,r2",wire(c1),wire(c2),flush=True)
    if not c2:
        if c1:
            print("EMPTY q0 Delta-drop: only the excluded same-pair r=0 at linear pivot",flush=True)
        else:
            print("OPEN q0 identically zero r pivot; no recovery on this scale",flush=True)
        return
    r = sc(km(c1,ki(c2)),-1)
    if not r:
        print("EMPTY q0 Delta-drop: both roots are the excluded same-pair r=0",flush=True)
        return

    def evalr(p):
        r2 = km(r,r)
        return add(add(p[0],km(r,p[1])),km(r2,p[2]))

    def jet(p):
        # The T derivative is taken BEFORE reduction modulo the scale polynomial.
        a,b,c = (pd(f,J)[1] for f in p)
        dT = evalr(tuple(pd(derivative(f),J)[1] for f in p))
        dr = add(b,sc(km(r,c),2))
        return evalr((a,b,c)),dT,dr

    Z = [[jet(p) for p in row] for row in rr]
    e,et,er = Z[0][0]
    assert not e and er and er == km(c2,r)
    U = tuple(row[1][0] for row in Z)
    V = tuple(row[2][0] for row in Z)
    print("unique nonbase residue r",wire(r),"Delta derivatives T,r",wire(et),wire(er),
          "high U,V",tuple(wire(a) for a in U),tuple(wire(a) for a in V),flush=True)
    ids = [i for i,u in enumerate(U) if u]
    if not ids:
        if any(V):
            print("EMPTY q0 Delta-drop by true high equations U=0,V!=0",flush=True)
        else:
            print("OPEN unexpected universal base at nonzero r; no quotient",flush=True)
        return
    i = ids[0]
    b0 = sc(km(V[i],ki(U[i])),-1)
    if any(add(km(b0,u),v) for u,v in zip(U,V,strict=True)):
        print("EMPTY q0 Delta-drop by incompatible three high equations",flush=True)
        return

    eij = {}
    for j,k in combinations(range(3),2):
        a,u,v = Z[j][1],Z[j][2],Z[k][1]
        w = Z[k][2]
        assert not sub(km(a[0],w[0]),km(v[0],u[0]))

        def deriv(h):
            return sub(add(km(a[h],w[0]),km(a[0],w[h])),
                       add(km(v[h],u[0]),km(v[0],u[h])))

        eps = km(deriv(2),ki(er))
        if deriv(1) != km(et,eps):
            print("EMPTY q0 Delta-drop by incompatible T,r first Hasse jets",j,k,flush=True)
            return
        eij[j,k],eij[k,j] = eps,sc(eps,-1)
    for j in range(3):
        eij[j,j] = ()
    iu = ki(U[i])
    mline = tuple((km(eij[i,j],iu),km(U[j],iu)) for j in range(3))
    assert mline[i] == ((),(1,))
    for j,k in combinations(range(3),2):
        if (sub(km(U[j],mline[k][0]),km(U[k],mline[j][0])) != eij[j,k] or
            sub(km(U[j],mline[k][1]),km(U[k],mline[j][1]))):
            print("EMPTY q0 Delta-drop by incompatible compensated pencil rows",j,k,flush=True)
            return
    print("forced B3/B4",wire(b0),"reference low read",i,"cross ratios",
          tuple(wire(eij[j,k]) for j,k in combinations(range(3),2)),flush=True)

    # Polynomials in the normalized low pencil parameter lambda, over K.
    def bt(a):
        a = list(a)
        while a and not a[-1]:
            a.pop()
        return tuple(a)

    def bc(k):
        return bt((pt((k,)),))

    b = bt((b0,))
    one = bc(1)

    def ba(a,b):
        return bt(add(a[i] if i < len(a) else (),b[i] if i < len(b) else ())
                  for i in range(max(len(a),len(b))))

    def bs(a,k):
        return bt(sc(x,k) for x in a)

    def bk(a,k):
        return bt(km(x,k) for x in a)

    def bm(a,b):
        if not a or not b:
            return ()
        x = [()]*(len(a)+len(b)-1)
        for i,c in enumerate(a):
            for j,d in enumerate(b):
                x[i+j] = add(x[i+j],km(c,d))
        return bt(x)

    def bd(a,b):
        assert b
        if len(a) < len(b):
            return (),a
        v = list(a)
        x = [()]*(len(a)-len(b)+1)
        q = ki(b[-1])
        for i in reversed(range(len(x))):
            c = km(v[i+len(b)-1],q)
            x[i] = c
            if c:
                for j,d in enumerate(b):
                    v[i+j] = sub(v[i+j],km(c,d))
        assert not any(v[len(b)-1:])
        return bt(x),bt(v[:len(b)-1])

    def ex(a,b):
        q,r = bd(a,b)
        assert not r and bm(q,b) == a
        return q

    def bg(a,b):
        while b:
            a,b = b,bd(a,b)[1]
        return bk(a,ki(a[-1])) if a else ()

    def br(a,g):
        return bd(a,g)[1]

    def bder(a):
        return bt(sc(a[i],i) for i in range(1,len(a)))

    def wpack(a):
        return b"".join(bytes(x).ljust(kt,b"\0") for x in a).hex() if a else "-"

    D = sc(pt((-1,20,-120,300,-330,132)),pow(132,-1,P))
    assert D == (21,3,29,45,21,1)
    d0,d1,d2,d3,d4,_ = D
    rd = ()
    for c in reversed(D):
        rd = add(mul((1,P-1),rd),pt((c,)))
    assert rd == sc(D,-1)

    k = ba(bt(mline[0]),bc(d1))
    j = bt(mline[1])
    p = bt(mline[2])
    print("normalized low pencil k,j,p",tuple(wpack(x) for x in (k,j,p)),flush=True)

    a = ba(b,bc(-d4))
    C = ba(ba(bc(d3),bs(a,d4)),bs(p,-1))
    alpha = ba(bm(a,a),C)
    beta = ba(ba(bs(j,-1),bm(p,a)),bc(d2))
    gamma = ba(ba(bs(k,-1),bm(j,a)),bc(d1))
    assert dg(alpha) <= 1
    f2r = ba(ba(bm(p,ba(bc(d3),bs(p,-1))),bs(j,d4)),
             ba(ba(bs(b,-d2),k),bc(-d1)))
    assert f2r == ba(ba(bm(p,alpha),bs(bm(b,beta),-1)),bs(gamma,-1))
    f2 = ba(bm(beta,beta),bm(alpha,f2r))
    last = ba(ba(bm(j,C),bc(-d0)),bs(a,-d1))
    f1 = ba(bm(gamma,beta),ba(bs(bm(alpha,gamma),-d4),bm(alpha,last)))
    assert dg(f1) <= 3 and dg(f2) <= 3
    if not alpha:
        print("EMPTY q0 Delta-drop orbit: exact alpha identically zero in this pencil",flush=True)
        return
    print("inverse quartic degrees",dg(f1),dg(f2),"wires",wpack(f1),wpack(f2),flush=True)
    if not f1 and not f2:
        print("OPEN both inverse polynomials identically zero; no finite lambda claim",flush=True)
        return
    g0 = bg(f1,f2)
    assert g0 and g0[-1] == (1,)
    g = ex(g0,bg(g0,bder(g0)))
    assert bg(g,bder(g)) == one
    g = ex(g,bg(g,alpha))
    print("common pencil fiber in lambda before and after alpha guard",wpack(g0),wpack(g),flush=True)
    if g == one:
        print("EMPTY fixed q0 Delta-drop orbit by exact unit inverse-pencil equations",flush=True)
        return

    def ri(a,m):
        u,v,z,w = m,br(a,m),(),one
        while v:
            q,t = bd(u,v)
            u,v,z,w = v,t,w,ba(z,bs(bm(q,w),-1))
        assert len(u) == 1 and u[0]
        v = br(bk(z,ki(u[0])),m)
        assert br(bm(a,v),m) == one
        return v

    def ra(a,b):
        return br(ba(a,b),g)

    def rm(a,b):
        return br(bm(a,b),g)

    def rc(k):
        return br(bc(k),g)

    def rs(a,k):
        return br(bs(a,k),g)

    s = ra(rm(beta,ri(alpha,g)),rc(-d4))
    q0 = ra(rm(a,s),br(C,g))
    q = (q0,rs(s,-1),one)
    R = (ra(br(a,g),rs(s,-1)),one)
    L = (br(k,g),br(j,g),br(p,g),br(b,g),one)

    def za(a,b):
        return bt(ra(a[i] if i < len(a) else (),b[i] if i < len(b) else ())
                  for i in range(max(len(a),len(b))))

    def zm(a,b):
        out = [()]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                out[i+j] = ra(out[i+j],rm(x,y))
        return bt(out)

    dr = zm(tuple(rc(c) for c in D),R)
    check = za(zm(L,q),tuple(rs(x,-1) for x in dr))
    assert dg(check) <= 0
    kappa = check[0] if check else ()
    Jref = ra(rc(2),rs(s,-1))
    Kref = ra(ra(rc(1),rs(s,-1)),q0)
    discr = ra(rm(Jref,Jref),rs(Kref,-4))
    paid = g
    for guard in (kappa,Kref,discr):
        paid = ex(paid,bg(paid,guard))
    assert bg(paid,alpha) == one and all(bg(paid,x) == one for x in (kappa,Kref,discr))
    print("exact inverse constant and reflected guards",tuple(wpack(x) for x in (kappa,Kref,discr)),
          "surviving modulus",wpack(paid),flush=True)
    if paid == one:
        print("EMPTY fixed q0 Delta-drop orbit by original inverse and finite-distinct guards",flush=True)
        return

    d = ra(br(b,g),rc(-22))
    JJ = rm(Jref,Jref)
    A = ra(rm(rm(discr,d),ra(rs(JJ,6),rs(Kref,-4))),
           rm(rm(Jref,Kref),ra(rs(JJ,6),rs(Kref,-22))))
    B = rs(ra(rm(Kref,ra(JJ,rs(Kref,-3))),rm(rm(d,Jref),discr)),-5)
    Nr = ra(ra(rm(A,A),rm(Jref,rm(A,B))),rm(Kref,rm(B,B)))
    survivor = bg(paid,Nr)
    bad = bg(survivor,B)
    print("oriented reverse remainder A,B",wpack(A),wpack(B),"norm",wpack(Nr),
          "permitted norm gcd",wpack(survivor),"simultaneous group",wpack(bad),flush=True)
    if bad != one:
        assert not br(A,bad)
        print("OPEN unexpected simultaneous A=B=0 on checked guards; do not remove",flush=True)
        return
    if survivor == one:
        print("EMPTY fixed q0 Delta-drop orbit by exact reverse compatibility",flush=True)
        return

    # Original oriented comparison, evaluated without a degree or field assumption on b.
    g = survivor
    rho = rs(rm(br(A,g),ri(B,g)),-1)
    y = ra(br(Jref,g),rs(rho,-1))
    assert rm(rho,y) == br(Kref,g)
    assert all(bg(g,w) == one for w in (rho,y,ra(rho,rs(y,-1))))
    assert not ra(ra(rm(rho,rho),rs(rm(br(Jref,g),rho),-1)),br(Kref,g))

    def evalD(x):
        w = ()
        for c in reversed(D):
            w = ra(rm(w,x),rc(c))
        return w

    def rp(x,n):
        ans = one
        for _ in range(n):
            ans = rm(ans,x)
        return ans

    dr,dy = evalD(rho),evalD(y)
    assert all(bg(g,w) == one for w in (dr,dy))
    term = ra(ra(rs(rm(y,y),6),rs(rm(y,rho),-15)),rs(rm(rho,rho),10))
    assert rm(rp(rho,5),dy) == rm(rm(rp(y,3),term),dr)
    print("OPEN exact inverse/reverse survivors, no physical r recovery",wpack(g),
          "oriented rho,y",wpack(rho),wpack(y),flush=True)

if __name__ == "__main__":
    main()
