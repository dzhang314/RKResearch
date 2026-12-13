"""Held single T=5 Δ-unit cubic projection and actual small inverse fibres."""
from hashlib import sha256
from itertools import permutations
from pathlib import Path
import os
import resource
import signal
import sys

P = 47
LEDGER = "96f46b18a7543b1a0f7b12c96cb532f03f1619ea29844a2f45aa6688ff3ae0e3"
PINS = [
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-q2-vertical-inverse-pencil-selector",
        "94a183f4cab5b1fd1b2c078d330397a549fdd3fe043d897d96ac3a299de17cee"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-five-scale-exact-vertical-selector",
        "d7a26d4f8a60964de0ce66a2344eee0509bebc54f07acba278669d3c8ba1d186"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-order-four-origin-disc",
        "1b6d0193de4b5c36d2f9ccedca03e364f145e4354a826e3a167a23f78434363a"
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
_KEEP = []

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

def inverse_fibre(J,F,cleared):
    # Verified residue field K=F47[r]/J, with no rational-support assumption.
    kt = dg(J)
    delta,u0,v0,u1,v1,u2,v2 = F
    assert delta
    def km(a,b):
        return pd(mul(a,b),J)[1]

    def ki(a):
        assert a
        u,v,z,w = J,a,(),(1,)
        while v:
            q,t = pd(u,v)
            u,v,z,w = v,t,w,sub(z,mul(q,w))
        assert len(u) == 1 and u[0]
        r = pd(sc(z,pow(u[0],-1,P)),J)[1]
        assert km(a,r) == (1,)
        return r

    # Polynomials in the normalized high read b, with K coefficients.
    def bt(a):
        a = list(a)
        while a and not a[-1]:
            a.pop()
        return tuple(a)

    def bc(k):
        return bt((pt((k,)),))

    b = ((),(1,))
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

    invd = ki(delta)
    k = ba(bk(bt((v0,u0)),invd),bc(d1))
    j = bk(bt((v1,u1)),invd)
    p = bk(bt((v2,u2)),invd)
    print("normalized low reads k,j,p",tuple(wpack(x) for x in (k,j,p)),flush=True)

    a = ba(b,bc(-d4))
    C = ba(ba(bc(d3),bs(a,d4)),bs(p,-1))
    alpha = ba(bm(a,a),C)
    beta = ba(ba(bs(j,-1),bm(p,a)),bc(d2))
    gamma = ba(ba(bs(k,-1),bm(j,a)),bc(d1))
    assert dg(alpha) == 2 and alpha[-1] == (1,)
    f2r = ba(ba(bm(p,ba(bc(d3),bs(p,-1))),bs(j,d4)),
             ba(ba(bs(b,-d2),k),bc(-d1)))
    assert f2r == ba(ba(bm(p,alpha),bs(bm(b,beta),-1)),bs(gamma,-1))
    f2 = ba(bm(beta,beta),bm(alpha,f2r))
    last = ba(ba(bm(j,C),bc(-d0)),bs(a,-d1))
    f1 = ba(bm(gamma,beta),ba(bs(bm(alpha,gamma),-d4),bm(alpha,last)))
    assert dg(f1) <= 3 and dg(f2) <= 3
    den = km(delta,km(delta,delta))
    assert tuple(bk(f,den) for f in (f1,f2)) == tuple(
        bt(pd(x,J)[1] for x in h) for h in cleared
    )
    print("inverse quartic degrees",dg(f1),dg(f2),"wires",wpack(f1),wpack(f2),flush=True)
    if not f1 and not f2:
        print("OPEN both inverse polynomials identically zero; no finite b claim",flush=True)
        return "OPEN"
    g0 = bg(f1,f2)
    assert g0 and g0[-1] == (1,)
    g = ex(g0,bg(g0,bder(g0)))
    assert bg(g,bder(g)) == one
    g = ex(g,bg(g,alpha))
    print("common pencil fiber before and after alpha guard",wpack(g0),wpack(g),flush=True)
    if g == one:
        print("EMPTY selected q2 orbit by exact unit inverse-pencil equations",flush=True)
        return "EMPTY"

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
        print("EMPTY selected q2 orbit by original inverse and finite-distinct guards",flush=True)
        return "EMPTY"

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
        return "OPEN"
    if survivor == one:
        print("EMPTY selected q2 orbit by exact reverse compatibility",flush=True)
        return "EMPTY"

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
    return "OPEN"

def main():
    assert __debug__ and len(sys.argv) <= 2
    cap(resource.RLIMIT_AS,1024**3)
    cap(resource.RLIMIT_CPU,18)
    cap(resource.RLIMIT_FSIZE,16*1024)
    signal.signal(signal.SIGALRM,timeout)
    signal.setitimer(signal.ITIMER_REAL,20)
    root = Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).resolve().parent.parent
    for slug,h in PINS:
        d = root/slug
        for line in checked(d/"SHA256SUMS",h).decode("ascii").splitlines():
            h,n = line.split("  ",1)
            assert Path(n).name == n
            checked(d/n,h)
    v,tri = (checked(root/n,h).decode("ascii").splitlines() for n,h in RECEIPTS)
    assert len(v) == 4
    assert v[0] == "fixed admitted bounds 260b0a002901 base 1e202a2e01 coefficient dimension 5"
    assert v[2] == "vertical exact degree 4 wire 1e202a2e01 nonvertical complement 2a01 base vertical 1e202a2e01"
    Jnv = tuple(bytes.fromhex("2a01"))
    assert Jnv == pt((-5,1))
    assert tri[-1] == "READY guarded triangular preprocessing only "+LEDGER
    rec = [s for s in tri if s.startswith(("BASE ","TRIPLES ","TRI "))]
    assert len(rec) == 7
    assert sha256("".join(s+"\n" for s in rec).encode("ascii")).hexdigest() == LEDGER
    tag,t = rec[1].split()
    tr = bytes.fromhex(t)
    assert tag == "TRIPLES" and len(tr) == 324 and all(x < P for x in tr)

    raw = [[tuple(pt(tr[i*108+j*36+k*12:i*108+j*36+(k+1)*12])
                    for k in range(3)) for j in range(3)] for i in range(3)]
    data = [[tuple(sc(x,w) for x in r) for r in block]
            for w,block in zip((1,2,10),raw,strict=True)]
    assert data[0][0] == data[1][0] == data[2][0]

    def at5(x):
        w = 0
        for t in reversed(x):
            w = (5*w+t)%P
        assert pd(x,Jnv)[1] == pc(w)
        return w

    triple = [[pt(at5(x) for x in p) for p in row] for row in data]
    assert all(dg(x) <= 2 for row in triple for x in row)
    assert triple[0][0] == triple[1][0] == triple[2][0]
    delta = triple[0][0]
    assert delta and delta[0] == 29
    F = [delta]+[p for row in triple for p in row[1:]]

    # Outer variable is b=B3/B4; each coefficient is an exact r polynomial.
    def bt(a):
        a = list(a)
        while a and not a[-1]:
            a.pop()
        return tuple(a)

    def ba(a,b):
        return bt(add(a[i] if i < len(a) else (),b[i] if i < len(b) else ())
                  for i in range(max(len(a),len(b))))

    def bs(a,k):
        return bt(sc(x,k) for x in a)

    def bm(a,b):
        if not a or not b:
            return ()
        out = [()]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                out[i+j] = add(out[i+j],mul(x,y))
        return bt(out)

    D = sc(pt((-1,20,-120,300,-330,132)),pow(132,-1,P))
    assert D == (21,3,29,45,21,1)
    d0,d1,d2,d3,d4,_ = D
    de = (delta,)
    b = ((),(1,))
    a = (pc(-d4),(1,))
    P0,J1,P2 = (bt((row[2],row[1])) for row in triple)
    CN = ba(bm(ba((pc(d3),),bs(a,d4)),de),bs(P2,-1))
    A = ba(bm(de,bm(a,a)),CN)
    B = ba(ba(bs(J1,-1),bm(P2,a)),bs(de,d2))
    Gm = ba(bs(P0,-1),bm(J1,a))
    assert dg(A) <= 2 and A[-1] == delta
    f2r = ba(ba(bs(P2,d3),bs(J1,d4)),ba(bs(bm(b,de),-d2),P0))
    F2 = ba(bm(de,bm(B,B)),bm(A,ba(bm(de,f2r),bs(bm(P2,P2),-1))))
    F1 = ba(ba(bm(de,bm(Gm,B)),bs(bm(de,bm(A,Gm)),-d4)),
            bm(A,ba(bm(J1,CN),bs(bm(bm(de,de),ba((pc(d0),),bs(a,d1))),-1))))
    assert all(dg(f) <= 3 and all(dg(x) <= 6 for x in f) for f in (F1,F2))
    print("T=5 admitted nonvertical Delta",wire(delta),"cleared inverse cubic wires",
          tuple(tuple(wire(x) for x in f) for f in (F1,F2)),flush=True)

    # Padded raw 3+3 Sylvester rows, multiplication/addition only, no pivot or leader division.
    rows = []
    for f in (F1,F2):
        for i in range(3):
            rows.append(((),)*i+f+((),)*(6-i-len(f)))
    numerator = ()
    for ix in permutations(range(6)):
        z = (1,)
        for i in range(6):
            z = mul(z,rows[i][ix[i]])
            if not z:
                break
        if sum(ix[i]>ix[j] for i in range(6) for j in range(i+1,6))%2:
            z = sc(z,-1)
        numerator = add(numerator,z)
    assert dg(numerator) <= 36
    print("raw padded b resultant degree",dg(numerator),"wire",wire(numerator),flush=True)
    if not numerator:
        print("OPEN zero padded determinant; no finite r classification",flush=True)
        return
    g = monic(numerator)
    guard = mul((0,1),delta)
    while True:
        bad = gcd(g,guard)
        if bad == (1,):
            break
        g = exact(g,bad)
    assert g[-1] == 1 and gcd(g,guard) == (1,)
    print("paid projected r support degree",dg(g),"wire",wire(g),flush=True)
    if g == (1,):
        print("EMPTY T=5 Delta-unit finite-distinct branch by padded necessary support",flush=True)
        return

    from flint import fmpz_mod_poly_ctx
    Ctx = fmpz_mod_poly_ctx(P)
    pg = Ctx(list(g))
    lc,fac = pg.factor()
    assert int(lc) == 1
    fac = sorted(fac,key=lambda item:(item[0].degree(),tuple(int(x) for x in item[0].coeffs())))
    _KEEP.extend((Ctx,pg,fac))
    back = Ctx([1])
    ledger = []
    for f,m in fac:
        assert f.is_monic() and f.is_irreducible() and f.gcd(back).is_one() and int(m) >= 1
        back = back*f**int(m)
        J = pt(int(x) for x in f.coeffs())
        assert 1 <= dg(J) <= 36 and gcd(J,delta) == gcd(J,(0,1)) == (1,)
        print("r factor",dg(J),int(m),wire(J),flush=True)
        status = inverse_fibre(J,tuple(pd(p,J)[1] for p in F),(F1,F2))
        assert status in ("EMPTY","OPEN")
        ledger.append((dg(J),status))
    assert back == pg and sum(d for d,_ in ledger) <= dg(g)
    print("geometric r branch degrees/status",tuple(ledger),flush=True)
    if all(s == "EMPTY" for _,s in ledger):
        print("EMPTY T=5 Delta-unit finite-distinct branch by exact original inverse/reverse",flush=True)
    else:
        print("OPEN remaining T=5 Delta-unit candidates; no original F/M claim",flush=True)

if __name__ == "__main__":
    main()
    sys.stdout.flush()
    sys.stderr.flush()
    os._exit(0)
