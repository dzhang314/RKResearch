"""Held exact original tenth test on one four-dimensional residue algebra."""
from hashlib import sha256
from pathlib import Path
import resource
import signal
import sys

P = 47
RECEIPT = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-marker-rank-one-midpoint-triples-selector/receipt.txt"
RECEIPT_SHA = "e2d523dd021e82400d6e4b323edf0c7cf4e550d74ab7ac937640e684f77b032b"
OLD = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-generic-finite-scales/replay.py"
OLD_SHA = "60832ed403fee3b42f985bf6d50b88ed2a128916cf5ec74596a08aeb426ea9c3"
PINS = [
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-marker-rank-one-midpoint-four-pair-reduction",
        "4964ce1665a6adc59e5ac9081acef5860c1233259da1b0eda78c27c9491ad1e4"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-marker-rank-one-midpoint-triples-selector",
        "ce390c1016be31c3bad2f22eb1d8dbfbc4be96e97faecfe51a23904ea9c40c00"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-generic-finite-scales",
        "7452359a978a0ffa796766fa828603f42c67e7065e08f25fd7b9268b2109e5d9"
    ]
]
printed = 0

class GuardFailure(Exception):
    pass

def say(*args):
    global printed
    line = " ".join(map(str,args)) + "\n"
    printed += len(line.encode("ascii"))
    if printed > 16*1024:
        raise SystemExit("OPEN stdout cap")
    print(line,end="",flush=True)

def stop_alarm(_sig,_frame):
    raise SystemExit("OPEN time cap")

def hard(kind, cap):
    _,lim = resource.getrlimit(kind)
    if lim != resource.RLIM_INFINITY:
        cap = min(lim,cap)
    resource.setrlimit(kind,(cap,cap))

def checked(path,digest):
    b = path.read_bytes()
    assert sha256(b).hexdigest() == digest, path
    return b

def extract(src,lo,hi):
    assert src.count(lo) == src.count(hi) == 1
    a,b = src.index(lo),src.index(hi)
    assert 0 <= a < b
    return src[a:b]

def main():
    assert __debug__ and len(sys.argv) <= 2
    hard(resource.RLIMIT_AS,1024**3)
    hard(resource.RLIMIT_FSIZE,64*1024)
    signal.signal(signal.SIGALRM,stop_alarm)
    signal.setitimer(signal.ITIMER_REAL,10)
    base = Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).resolve().parent.parent
    for n,digest in PINS:
        packet = base/n
        for row in checked(packet/"SHA256SUMS",digest).decode().splitlines():
            dh,f = row.split("  ",1)
            checked(packet/f,dh)
    observed = checked(base/RECEIPT,RECEIPT_SHA).decode("ascii").splitlines()
    assert observed[-2] == "checked scale factors/geometric scales/geometric pairs/vertical scales 5 10 12 0"
    selected = [s for s in observed if s.startswith("OPEN-factor 2 2 ")]
    assert selected == ["OPEN-factor 2 2 141801 0a221a040100"]
    _,dt,dr,hh,rr = selected[0].split()
    assert (int(dt),int(dr)) == (2,2)
    hb,rb = bytes.fromhex(hh),bytes.fromhex(rr)
    assert len(hb) == 3 and len(rb) == 6 and all(c < P for c in hb+rb)

    from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx
    h = fmpz_mod_poly_ctx(P)(list(hb))
    assert h.degree() == 2 and h.is_monic() and h.is_irreducible()
    K = fq_default_ctx(modulus=h,var="a",fq_type="FQ_NMOD")
    R = fq_default_poly_ctx(K)
    a = K.gen()
    assert a*a+24*a+20 == K(0)
    G = R([K(list(rb[j:j+2])) for j in range(0,len(rb),2)])
    assert G.degree() == 2 and G.is_monic()
    assert G[0] == K(10)+34*a and G[1] == K(26)+4*a
    disc = G[1]**2-4*G[0]
    assert disc == K(34)+17*a and disc != K(0)
    char = disc**((P*P-1)//2)
    assert char == K(1) or char == K(-1)
    lc,fac = G.factor()
    assert lc == K(1) and len(fac) in (1,2)

    def pack_k(x):
        b = bytes(int(u)%P for u in x.to_list())
        assert len(b) <= 2
        return b.ljust(2,b"\x00")

    def pack(p):
        return b"".join(pack_k(x) for x in p.coeffs()).hex()

    fac = sorted(fac,key=lambda f:(f[0].degree(),pack(f[0])))
    assert [f.degree() for f,_ in fac] == ([1,1] if char == K(1) else [2])
    back = R([K(1)])
    for f,e in fac:
        assert int(e) == 1 and f.is_monic() and f.gcd(back).is_one()
        back = back*f
    assert back == G
    say("PAID fixed scale/r algebra; degrees",h.degree(),G.degree(),
        tuple(f.degree() for f,_ in fac),"factor wires",tuple(pack(f) for f,_ in fac))

    src = checked(base/OLD,OLD_SHA).decode()
    xp = extract(src,"class XP:\n","\nstart=monotonic()\n")
    raw = extract(src,"def quo(a,b):\n","\nG=sqs[0].n.gcd(sqs[1].n)\n")
    # Add unit checks before the literal original divisions. No formula replaced.
    named = (
        ("kap=H0(r)/(3*A*f(r))", 'pay("scale, filled and harmonic endpoint",t,A,r,2-r)'),
        ("Q=quo(H,x-r)/h2", 'pay("original harmonic leader h2",h2)'),
        ("e,j=-Q[1],Q[0];Q2=Q(RF(2));xi=(e-2)/j;gamma=20-8*e+3*j",
         'pay("original Q(0), Q(2)",Q[0],Q(RF(2)))'),
        ("zeta=-(d0+2*d+a*gamma*(xi*r-1)/4)/(a*r*(1-2*xi))",
         'pay("first secant denominator",a,r,1-2*xi)'),
        ("pi=a*r*(gamma/4-2*zeta)/(d-a*zeta)", 'pay("old late-product denominator l",d-a*zeta)'),
        ("chi=1-3*j/(2*pi)", 'pay("old late product pi",pi)'),
        ("ellp=Q2/(2*zeta-RF(2)*chi/3-3*e+3*j/2+RF(14)/3)",
         'pay("old ell-plus denominator",2*zeta-RF(2)*chi/3-3*e+3*j/2+RF(14)/3)'),
        ("assert B10.degree()==2", 'pay("physical tenth quadratic leader",B10[2])'),
        ("k=(RR[0]*V[1]-RR[1]*V[0])/det", 'pay("original silent two-square unit determinant",det)'),
    )
    for row,before in named:
        assert raw.splitlines().count(row) == 1
        raw = raw.replace("\n"+row+"\n","\n"+before+"\n"+row+"\n",1)
    assert raw.count("\npay(") == len(named)
    assert raw.rstrip().endswith("sqs.append(res)")
    xcode = compile(xp,str(base/OLD)+":XP-only","exec")
    mcode = compile(raw,str(base/OLD)+":physical-tenth-only","exec")

    def run(g):
        # Field product split was verified above. Represent only this factor.
        z,o = R([K(0)]),R([K(1)])
        ptype = type(z)
        checks = []

        def inv(p):
            p = p%g
            if p.is_zero():
                raise GuardFailure("unlisted actual denominator reduced to zero")
            u,v,L,M = g,p,z,o
            while not v.is_zero():
                q,w = divmod(u,v)
                u,v,L,M = v,w,M,L-q*M
            assert u.degree() == 0 and u[0] != K(0)
            a0 = (L*R([K(1)/u[0]]))%g
            assert (p*a0)%g == o
            return a0

        class RF:
            def __init__(self,v=0):
                if isinstance(v,RF):
                    self.p = v.p
                elif isinstance(v,int):
                    self.p = R([K(v)])
                else:
                    assert isinstance(v,ptype)
                    self.p = v%g

            def __bool__(self):
                return not self.p.is_zero()

            def __eq__(self,v):
                if not isinstance(v,(RF,int,ptype)):
                    return NotImplemented
                return self.p == RF(v).p

            def __neg__(self):
                return RF(-self.p)

            def __add__(self,v):
                if not isinstance(v,(RF,int,ptype)):
                    return NotImplemented
                return RF(self.p+RF(v).p)
            __radd__ = __add__

            def __sub__(self,v):
                if not isinstance(v,(RF,int,ptype)):
                    return NotImplemented
                return RF(self.p-RF(v).p)

            def __rsub__(self,v):
                if not isinstance(v,(RF,int,ptype)):
                    return NotImplemented
                return RF(RF(v).p-self.p)

            def __mul__(self,v):
                if not isinstance(v,(RF,int,ptype)):
                    return NotImplemented
                return RF(self.p*RF(v).p)
            __rmul__ = __mul__

            def __truediv__(self,v):
                if not isinstance(v,(RF,int,ptype)):
                    return NotImplemented
                return RF(self.p*inv(RF(v).p))

            def __rtruediv__(self,v):
                if not isinstance(v,(RF,int,ptype)):
                    return NotImplemented
                return RF(RF(v).p*inv(self.p))

            def __pow__(self,n):
                assert isinstance(n,int)
                if n < 0:
                    return RF(inv(self.p))**(-n)
                a,v = RF(1),self
                while n:
                    if n%2:
                        a = a*v
                    n //= 2
                    if n:
                        v = v*v
                return a

        def pay(label,*xs):
            if any(not RF(x) for x in xs):
                raise GuardFailure(label)
            checks.append(label)

        env = {"RF":RF,"t0":R([a]),"r0":R([K(0),K(1)]),"pay":pay}
        try:
            exec(xcode,env)
            exec(mcode,env)
        except GuardFailure as e:
            say("OPEN-factor",pack(g),"degree",g.degree(),"first unpaid",str(e),
                "paid",tuple(checks))
            return False

        assert len(checks) == len(named)
        B10 = env["B10"]/env["B10"][2]
        sqrs,sqs = env["sqrs"],env["sqs"]
        assert len(sqrs) == len(sqs) == 2 and all(s.degree() <= 1 for s in sqrs)
        def gcd(u,v):
            while v.degree() >= 0:
                u,v = v,u%v
            q = u/u[u.degree()]
            assert q[q.degree()] == RF(1)
            return q

        j = gcd(gcd(B10,sqrs[0]),sqrs[1])
        assert 0 <= j.degree() <= 2
        assert (B10%j).degree() == -1 and all((z%j).degree() == -1 for z in sqrs)
        if j.degree():
            assert all(not n for n in sqs)
        say("physical tenth",pack(g),"paid",tuple(checks),
            "B10",tuple(pack(v.p) for v in B10.a),
            "norms",tuple(pack(v.p) for v in sqs),
            "common gcd",tuple(pack(v.p) for v in j.a))
        if j.degree():
            say("OPEN-factor",pack(g),"degree",g.degree(),
                "same tenth residue survives both squares; no lift")
            return False
        return True

    excluded,remaining = 0,0
    for g,_ in fac:
        if run(g):
            excluded += 2*g.degree()
        else:
            remaining += 2*g.degree()
    assert excluded+remaining == 4
    say("physical tenth geometric pairs excluded/open",excluded,remaining)
    if remaining:
        say("OPEN only stated fixed residue pairs; no further calculation")
    else:
        say("EMPTY all four midpoint residue pairs by original physical tenth")

if __name__ == "__main__":
    main()
