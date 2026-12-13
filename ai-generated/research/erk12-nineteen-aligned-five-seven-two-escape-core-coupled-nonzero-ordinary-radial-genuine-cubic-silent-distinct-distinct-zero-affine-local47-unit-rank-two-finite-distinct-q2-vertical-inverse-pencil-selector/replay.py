"""Held exact inverse line and reverse comparison at one paid q2 scale orbit."""
from ast import literal_eval
from hashlib import sha256
from pathlib import Path
import resource
import signal
import sys

P = 47
PINS = [
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-q2-vertical-double-r-base-selector",
        "e94317fe00da21b255d91f2da96f552807f362a67099db92e9674fee2a825f65"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-polynomial-inverse-projection",
        "4c35cb58a46b4552c31c7e0644dbc0f0689625ab63cfe8447f7312285962cb6d"
    ]
]
RECEIPT = [
    "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-q2-vertical-double-r-base-selector/receipt.txt",
    "5667541594685a4e61281a02355817b007696eaf6a64e19a218dffdb826281c4"
]
IDS = {
    "t33": ((14,1),("04","0a","2a","08","06","1f","1c")),
    "t38": ((9,1),("21","10","1d","21","0e","12","0f")),
    "quadratic": ((45,23,1),("092b","2427","0d12","1d2c","0e0e","1713","2c23")),
}
NAMES = ("Delta","U0","V0","U1","V1","U2","V2")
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
    assert __debug__
    if len(sys.argv) not in (2,3) or sys.argv[1] not in IDS:
        raise SystemExit("select precisely one fixed orbit: "+", ".join(IDS))
    label = sys.argv[1]
    cap(resource.RLIMIT_AS,128*1024**2)
    cap(resource.RLIMIT_CPU,4)
    cap(resource.RLIMIT_FSIZE,16*1024)
    signal.signal(signal.SIGALRM,timeout)
    signal.setitimer(signal.ITIMER_REAL,5)
    root = Path(sys.argv[2]) if len(sys.argv) == 3 else Path(__file__).resolve().parent.parent
    for slug,h in PINS:
        path = root/slug
        for line in checked(path/"SHA256SUMS",h).decode("ascii").splitlines():
            h,n = line.split("  ",1)
            assert Path(n).name == n
            checked(path/n,h)
    n,h = RECEIPT
    w = checked(root/n,h).decode("ascii").splitlines()
    assert "common-double-scale 1e202a2e01 d2-unit 1e202a2e01 d2-drop 01 unpaid-scale 01" in w
    assert w[-1] == "all four vertical scales force original z column to vanish at nonbase r"
    J,expected = IDS[label]
    prefix = "p2-field "+wire(J)+" coefficients "
    ln = [s.removeprefix(prefix) for s in w if s.startswith(prefix)]
    assert len(ln) == 1
    assert literal_eval(ln[0]) == tuple(zip(NAMES,expected,strict=True))
    q2 = mul(mul(IDS["t33"][0],IDS["t38"][0]),IDS["quadratic"][0])
    assert q2 == tuple(bytes.fromhex("1e202a2e01")) and gcd(q2,derivative(q2)) == (1,)
    assert exact(q2,J) and J[-1] == 1 and dg(J) in (1,2)
    assert (23**2-4*45)%P == 20 and pow(20,23,P) == P-1
    kt = dg(J)
    F = [tuple(bytes.fromhex(s)) for s in expected]
    assert all(dg(a) < kt and a == pt(a) for a in F)
    delta,u0,v0,u1,v1,u2,v2 = F
    assert delta

    # Scale field K = F47[T]/J; multiplying only degree-one representatives.
    def km(a,b):
        return pd(mul(a,b),J)[1]

    def ki(a):
        assert a
        r,b,k = (1,),a,P**kt-2
        while k:
            if k&1:
                r = km(r,b)
            b = km(b,b)
            k >>= 1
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
    print("fixed scale",label,"field",wire(J),"p2 units",expected,flush=True)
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
    assert dg(f1) <= 4 and dg(f2) <= 4
    print("inverse quartic degrees",dg(f1),dg(f2),"wires",wpack(f1),wpack(f2),flush=True)
    if not f1 and not f2:
        print("OPEN both inverse polynomials identically zero; no finite b claim",flush=True)
        return
    g0 = bg(f1,f2)
    assert g0 and g0[-1] == (1,)
    g = ex(g0,bg(g0,bder(g0)))
    assert bg(g,bder(g)) == one
    g = ex(g,bg(g,alpha))
    print("common pencil fiber before and after alpha guard",wpack(g0),wpack(g),flush=True)
    if g == one:
        print("EMPTY selected q2 orbit by exact unit inverse-pencil equations",flush=True)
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
        print("EMPTY selected q2 orbit by original inverse and finite-distinct guards",flush=True)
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
        print("EMPTY selected q2 orbit by exact reverse compatibility",flush=True)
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
