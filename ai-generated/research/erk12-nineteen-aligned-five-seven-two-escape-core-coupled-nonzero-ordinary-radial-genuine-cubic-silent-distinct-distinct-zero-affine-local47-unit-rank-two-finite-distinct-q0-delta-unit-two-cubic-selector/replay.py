"""Held q0 Delta-unit proof: two actual cubics and one degree-nine support."""
from ast import literal_eval
from hashlib import sha256
from pathlib import Path
import os
import resource
import signal
import sys

P = 47
LEDGER = "96f46b18a7543b1a0f7b12c96cb532f03f1619ea29844a2f45aa6688ff3ae0e3"
PINS = [
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-q0-delta-drop-hasse-pencil-selector",
        "8cc195ecaf009b8ffb7fe6da52989d4bfd0151c65fb17ff553ad538e592f9bcf"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-delta-drop-degree-1642-quotient-selector",
        "fdcd07bb4b0f41564537e6a0b77f3a3e16dfcc1654c119c666906bef39f7310f"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-delta-drop-high-minor-remainder-selector",
        "8c2d0f9fa7fa17c3a7c81bf7bd853139abc8c9042145225394601998100dc5d8"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-q2-vertical-inverse-pencil-selector",
        "94a183f4cab5b1fd1b2c078d330397a549fdd3fe043d897d96ac3a299de17cee"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-fixed-line-universal-base-safe-deflation",
        "6ebe5f92f5a92ec5081201a0627bbe7ca2cd9fbf03716d718c319fdf0f72819e"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-global-inverse-cubic-syzygy",
        "40ad82bb5eb8720204f2fd9c352a9a0bc792f090b8f674f1ddf885dad3effaf7"
    ]
]
FILES = {
    "tri": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-guarded-rank-zero-triangular-preprocessing/receipt.txt",
        "c6e36f2517137b9b4a8c2475cae232faeea52dbea825667146a67fe3de6ed90e"
    ],
    "quo": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-delta-drop-high-minor-remainder-selector/receipt.txt",
        "eb8ff93cd37c5cd380653418600be15c2b00c8a126e1d75b6a2aa519187b9774"
    ],
    "witness": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-q0-delta-drop-hasse-pencil-selector/receipt.txt",
        "9878608257ba6ee7b5b95a131f451a0b374cc70b2cdd4d46e172a7a97eef7dc6"
    ],
    "kernel": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-delta-drop-degree-1642-quotient-selector/replay.py",
        "ed66b014fa115254a0936be7312778dbdad2841d4280e0e944b0ea4aba98bd1a"
    ]
}
D = (21,3,29,45,21,1)
OLD1 = "2917020d25100810162d280f1326181c"
OLD2 = "060a0a1608202b251d071e110f0e0224"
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
        out = src.read(512*1024-incoming+1)
    incoming += len(out)
    assert incoming <= 512*1024 and sha256(out).hexdigest() == digest,path
    return out

def coefficient_setup(src,tr,quo_receipt):
    lo,hi = "    from flint import fmpz_mod_poly_ctx\n","    q0 = C([10,16,28,7,1])\n"
    assert src.count(lo) == src.count(hi) == 1
    tail = src.split(lo,1)[1]
    assert hi in tail
    fragment = lo+tail.split(hi,1)[0]
    env = dict(globals())
    exec(compile("def setup(tr,quo_receipt):\n"+fragment+
                 "    return C,z,o,T,Delta,U,V,W,wire,exact\n",
                 "verified-common-triples-setup","exec"),env)
    return env["setup"](tr,quo_receipt)

def trim(a):
    a = list(a)
    while a and a[-1].is_zero():
        a.pop()
    return tuple(a)

def pexact(a,b):
    q,r = divmod(a,b)
    assert r.is_zero() and q*b == a
    return q

def coeff(f,j,o):
    return f[j] if j <= f.degree() else o

def modpow(a,n,f,o):
    out = o
    while n:
        if n&1:
            out = (out*a)%f
        a = (a*a)%f
        n >>= 1
    return out

class H:
    """Polynomials in h over K[z] or the indicated verified residue field."""
    def __init__(self,S,K,modulus=None):
        self.S,self.K,self.mod = S,K,modulus
        self.z,self.o = S([K(0)]),S([K(1)])
        self.h = (self.z,self.o)

    def red(self,a):
        return a if self.mod is None else a%self.mod

    def const(self,c):
        return trim((self.red(c),))

    def int(self,c):
        return self.const(self.o*c)

    def reduct(self,a):
        return trim(self.red(u) for u in a)

    def add(self,a,b):
        return trim(self.red((a[i] if i<len(a) else self.z)+
                             (b[i] if i<len(b) else self.z))
                    for i in range(max(len(a),len(b))))

    def neg(self,a):
        return trim(-x for x in a)

    def sub(self,a,b):
        return self.add(a,self.neg(b))

    def scale(self,a,c):
        return trim(self.red(x*c) for x in a)

    def mul(self,a,b):
        if not a or not b:
            return ()
        out = [self.z]*(len(a)+len(b)-1)
        for i,u in enumerate(a):
            for j,v in enumerate(b):
                out[i+j] = out[i+j]+u*v
        return self.reduct(out)

    def invbase(self,a):
        assert self.mod is not None
        a = self.red(a)
        u,v,c,d = self.mod,a,self.z,self.o
        while not v.is_zero():
            q,r = divmod(u,v)
            u,v,c,d = v,r,d,c-q*d
        assert u.degree() == 0 and not u.is_zero()
        out = self.red(c*(self.K(1)/u[0]))
        assert self.red(a*out) == self.o
        return out

    def divmod(self,a,b):
        assert self.mod is not None and b
        v = list(a)
        out = [self.z]*max(0,len(a)-len(b)+1)
        iv = self.invbase(b[-1])
        for i in reversed(range(len(out))):
            c = self.red(v[i+len(b)-1]*iv)
            out[i] = c
            for j,y in enumerate(b):
                v[i+j] = self.red(v[i+j]-c*y)
        assert all(x.is_zero() for x in v[len(b)-1:])
        return trim(out),trim(v[:len(b)-1])

    def rem(self,a,b):
        return self.divmod(a,b)[1]

    def exact(self,a,b):
        q,r = self.divmod(a,b)
        assert not r and self.mul(q,b) == a
        return q

    def gcd(self,a,b):
        while b:
            a,b = b,self.rem(a,b)
        return self.scale(a,self.invbase(a[-1])) if a else ()

    def derivative(self,a):
        return trim(x*i for i,x in enumerate(a[1:],1))

    def invh(self,a,g):
        u,v,c,d = g,self.rem(a,g),(),self.int(1)
        while v:
            q,r = self.divmod(u,v)
            u,v,c,d = v,r,d,self.sub(c,self.mul(q,d))
        assert len(u) == 1
        ans = self.rem(self.scale(c,self.invbase(u[0])),g)
        assert self.rem(self.mul(a,ans),g) == self.int(1)
        return ans

    def compose(self,f,x):
        a = ()
        for c in reversed(f):
            a = self.add(self.mul(a,x),self.const(c))
        return a

def inverse_cubics(HH,b,m):
    add,sub,mul = HH.add,HH.sub,HH.mul
    sc = lambda a,k: HH.scale(a,HH.o*k)
    d0,d1,d2,d3,d4,_ = D
    m0,j,p = m
    k = add(m0,HH.int(d1))
    a = sub(b,HH.int(d4))
    C = sub(add(HH.int(d3),sc(a,d4)),p)
    alpha = add(mul(a,a),C)
    beta = add(sub(mul(p,a),j),HH.int(d2))
    gamma = add(sub(mul(j,a),k),HH.int(d1))
    psi = add(add(mul(p,sub(HH.int(d3),p)),sc(j,d4)),sub(m0,sc(b,d2)))
    assert psi == sub(sub(mul(p,alpha),mul(b,beta)),gamma)
    f2 = add(mul(beta,beta),mul(alpha,psi))
    chi = sub(sub(sub(mul(j,C),HH.int(d0)),sc(a,d1)),sc(gamma,d4))
    f1 = add(mul(gamma,beta),mul(alpha,chi))
    j3 = sub(add(mul(gamma,gamma),mul(alpha,add(sub(mul(p,k),mul(j,j)),
                                                 sub(sc(j,d2),sc(p,d1))))),
             mul(beta,add(HH.int(d0),mul(a,k))))
    assert sub(mul(beta,f1),mul(gamma,f2)) == mul(alpha,j3)
    assert max(len(f) for f in (f1,f2,j3)) <= 4
    return (f2,f1,j3), (k,a,C,alpha,beta)

def bezout(f,g):
    assert len(f) == len(g) == 4
    def c(i,j):
        return f[i]*g[j]-g[i]*f[j]
    d10,d20,d30,d21,d31,d32 = c(1,0),c(2,0),c(3,0),c(2,1),c(3,1),c(3,2)
    mid = d21+d30
    return -(d10*(mid*d32-d31*d31)-d20*(d20*d32-d31*d30)+d30*(d20*d31-mid*d30))

def check_irred(f,x,o):
    n = f.degree()
    assert 1 <= n <= 9 and f.is_monic()
    b = x%f
    powers = [b]
    for _ in range(n):
        powers.append(modpow(powers[-1],P**4,f,o))
    assert powers[-1] == b
    for p in (2,3,5,7):
        if n%p==0:
            assert f.gcd(powers[n//p]-b).is_one()

def fibre(HH,z,zf,order,polys,b,m,aux,rstar,d2,rows,show):
    # One certified z factor; every h root is retained, not just base-field roots.
    f2,f1,j3 = (HH.reduct(p) for p in polys)
    assert len(f1) == len(f2) == 4
    common = HH.gcd(f2,f1)
    assert common and 1 <= len(common)-1 <= order
    seq = HH.gcd(common,j3)
    assert seq
    g = HH.exact(seq,HH.gcd(seq,HH.derivative(seq)))
    one = HH.int(1)
    assert HH.gcd(g,HH.derivative(g)) == one
    k,a,CC,alpha,beta = (HH.reduct(p) for p in aux)
    b = HH.reduct(b)
    m = tuple(HH.reduct(p) for p in m)
    # The r=0 base guard is read on the recovered actual r numerator.
    rn = HH.add(HH.const(z),HH.scale(HH.h,rstar*d2))
    for guard in (alpha,HH.h,rn):
        g = HH.exact(g,HH.gcd(g,guard))
    print("fixed z factor",zf.degree(),show(zf),"h common/paid",len(seq)-1,len(g)-1,flush=True)
    if g == one:
        return 0

    def red(x): return HH.rem(x,g)
    def add(x,y): return red(HH.add(x,y))
    def sub(x,y): return red(HH.sub(x,y))
    def mul(x,y): return red(HH.mul(x,y))
    def sm(x,n): return red(HH.scale(x,HH.o*n))
    def ci(n): return HH.int(n)

    assert all(HH.gcd(g,w) == one for w in (alpha,HH.h,rn))
    r = mul(rn,HH.invh(HH.scale(HH.h,d2),g))
    delta = sub(HH.scale(r,d2),HH.const(rstar*d2))
    assert mul(delta,HH.h) == HH.const(z)
    assert all(HH.gcd(g,p) == one for p in (r,delta))
    for i,(u,v) in enumerate(rows):
        ur = add(HH.const(u[0]),HH.scale(r,u[1]))
        vr = add(HH.const(v[0]),HH.scale(r,v[1]))
        assert mul(delta,m[i]) == add(mul(ur,b),vr)

    S = sub(mul(beta,HH.invh(alpha,g)),ci(D[4]))
    p0 = add(mul(a,S),CC)
    q = (p0,sm(S,-1),one)
    L = (red(k),red(m[1]),red(m[2]),red(b),one)
    check = [() for _ in range(7)]
    for i,x in enumerate(L):
        for j,y in enumerate(q):
            check[i+j] = add(check[i+j],mul(x,y))
    ars = sub(a,S)
    for i,c in enumerate(D):
        check[i] = sub(check[i],sm(ars,c))
        check[i+1] = sub(check[i+1],ci(c))
    assert not any(check[1:])
    kappa = check[0]
    J = sub(ci(2),S)
    Kref = add(sub(one,S),p0)
    discr = sub(mul(J,J),sm(Kref,4))
    for guard in (kappa,Kref,discr):
        g = HH.exact(g,HH.gcd(g,guard))
    print("inverse constant/reflected guard degree",len(g)-1,flush=True)
    if g == one:
        return 0

    # Original ordered reverse row in the two-dimensional reflected root algebra.
    def pa(A,B): return add(A[0],B[0]),add(A[1],B[1])
    def ps(A,B): return sub(A[0],B[0]),sub(A[1],B[1])
    def pc(A,n): return sm(A[0],n),sm(A[1],n)
    def pm(A,B):
        v = mul(A[1],B[1])
        return (sub(mul(A[0],B[0]),mul(Kref,v)),
                add(add(mul(A[0],B[1]),mul(A[1],B[0])),mul(J,v)))
    def pp(A,n):
        out = (one,())
        for _ in range(n):
            out = pm(out,A)
        return out
    def pd(A):
        u = ((),())
        for c in reversed(D):
            u = pa(pm(u,A),(ci(c),()))
        return u
    X,Y = ((),one),(red(J),ci(-1))
    term = pa(ps(pc(pp(Y,2),6),pc(pm(Y,X),15)),pc(pp(X,2),10))
    A,B = ps(pm(pp(X,5),pd(Y)),pm(pm(pp(Y,3),term),pd(X)))
    norm = add(add(mul(A,A),mul(J,mul(A,B))),mul(Kref,mul(B,B)))
    survivor = HH.gcd(g,norm)
    bad = HH.gcd(survivor,B)
    unresolved = len(bad)-1
    if bad != one:
        assert not HH.rem(A,bad)
        print("OPEN simultaneous ordered reverse zeros in h",
              tuple(show(a) for a in bad),flush=True)
    g = HH.exact(survivor,bad)
    if g == one:
        print("unit-reverse-leader support EMPTY",flush=True)
        return unresolved
    assert HH.gcd(g,B) == one
    rho = sm(mul(A,HH.invh(B,g)),-1)
    y = sub(J,rho)
    assert mul(rho,y) == red(Kref)
    assert all(HH.gcd(g,red(x)) == one for x in (rho,y,sub(rho,y),r))
    def ep(x,n):
        a = one
        for _ in range(n):
            a = mul(a,x)
        return a
    def ed(x):
        a = ()
        for c in reversed(D):
            a = add(mul(a,x),ci(c))
        return a
    dr,dy = ed(rho),ed(y)
    assert HH.gcd(g,dr) == HH.gcd(g,dy) == one
    term = add(sub(sm(ep(y,2),6),sm(mul(y,rho),15)),sm(ep(rho,2),10))
    assert mul(ep(rho,5),dy) == mul(mul(ep(y,3),term),dr)
    def showh(x): return tuple(show(a) for a in red(x))
    print("OPEN guarded h factor and actual residue reads",tuple(show(x) for x in g),
          "r,matched,other",showh(r),showh(rho),showh(y),flush=True)
    return unresolved+len(g)-1

def main():
    assert __debug__ and len(sys.argv) <= 2
    cap(resource.RLIMIT_AS,1024**3)
    cap(resource.RLIMIT_CPU,8)
    cap(resource.RLIMIT_FSIZE,16*1024)
    signal.signal(signal.SIGALRM,timeout)
    signal.setitimer(signal.ITIMER_REAL,10)
    root = Path(sys.argv[1]) if len(sys.argv)==2 else Path(__file__).resolve().parent.parent
    for slug,digest in PINS:
        folder = root/slug
        for line in checked(folder/"SHA256SUMS",digest).decode("ascii").splitlines():
            h,n = line.split("  ",1)
            assert Path(n).name == n
            checked(folder/n,h)
    dat = {k:checked(root/n,digest).decode("ascii") for k,(n,digest) in FILES.items()}
    tri,quo,old = (dat[k].splitlines() for k in ("tri","quo","witness"))
    assert tri[-1] == "READY guarded triangular preprocessing only "+LEDGER
    rec = [s for s in tri if s.startswith(("BASE ","TRIPLES ","TRI "))]
    assert len(rec)==7 and sha256("".join(s+"\n" for s in rec).encode("ascii")).hexdigest()==LEDGER
    tag,t = rec[1].split()
    tr = bytes.fromhex(t)
    assert tag=="TRIPLES" and len(tr)==324 and all(x<P for x in tr)
    assert old[-3] == "inverse quartic degrees 3 3 wires "+OLD1+" "+OLD2
    assert old[-2] == "common pencil fiber in lambda before and after alpha guard 01000000 01000000"
    assert old[-1] == "EMPTY fixed q0 Delta-drop orbit by exact unit inverse-pencil equations"

    C,_,_,_,Delta,U,V,W,_,_ = coefficient_setup(dat["kernel"],tr,quo)
    from flint import fq_default_ctx,fq_default_poly_ctx
    q0 = C([10,16,28,7,1])
    assert q0.is_monic() and q0.is_irreducible() and q0.gcd(q0.derivative()).is_one()
    K = fq_default_ctx(modulus=q0,var="a",fq_type="FQ_NMOD")
    R = fq_default_poly_ctx(K)
    x = R.gen()
    zero,one = K(0),K(1)
    _KEEP.extend((q0,K,R,x))
    assert K.gen()**4+7*K.gen()**3+28*K.gen()**2+16*K.gen()+10 == zero
    kz,ko = R([zero]),R([one])
    def eval_D(t):
        out = kz
        for c in reversed(D):
            out = out*t+c
        return out
    assert D == tuple((v*pow(132,-1,P))%P for v in (-1,20,-120,300,-330,132))
    assert (eval_D(x)+eval_D(ko-x)).is_zero()

    def into(p):
        p %= q0
        return K([int(v)%P for v in p.coeffs()]) if not p.is_zero() else zero
    def pr(p): return R([into(a) for a in p])
    def sw(a):
        raw = bytes(int(v)%P for v in a.to_list())
        assert len(raw)<=4
        return raw.ljust(4,b"\0").hex()
    def show(a):
        return "".join(sw(c) for c in a.coeffs()) if not a.is_zero() else "-"

    delta = pr(Delta)
    U,V = tuple(map(pr,U)),tuple(map(pr,V))
    assert all(p.degree()<=2 and coeff(p,0,zero)==zero for p in (delta,*U,*V))
    dd = pexact(delta,x)
    assert dd.degree()==1 and [sw(dd[j]) for j in (0,1)]==["1b111520","27182911"]
    d2 = dd[1]
    rstar = -dd[0]/d2
    assert sw(rstar)=="22262108" and rstar!=zero and d2!=zero
    u,v = (tuple(pexact(p,x) for p in t) for t in (U,V))
    ev = lambda p: coeff(p,0,zero)+coeff(p,1,zero)*rstar
    us,vs = tuple(map(ev,u)),tuple(map(ev,v))
    assert us[0]!=zero
    b0 = -vs[0]/us[0]
    assert sw(b0)=="102b0a15" and all(a*b0+b==zero for a,b in zip(us,vs,strict=True))
    c = tuple(pexact(a*b0+b,dd) for a,b in zip(u,v,strict=True))
    assert all(a.degree()<=0 for a in c)
    c = tuple(coeff(a,0,zero) for a in c)
    for i in (1,2):
        assert pr(W[i]) == U[0]*c[i]-U[i]*c[0]

    HH = H(R,K)
    # z is b-b0, and h=(b-b0)/delta after the old r base cancellation.
    b = HH.const(R([b0])+x)
    m = tuple(HH.add(HH.const(R([cc])+x*(coeff(a,1,zero)/d2)),
                     HH.scale(HH.h,ss)) for a,cc,ss in zip(u,c,us,strict=True))
    polys,aux = inverse_cubics(HH,b,m)
    assert all(c.degree()+i<=3 for f in polys for i,c in enumerate(f) if not c.is_zero())
    assert all(len(f)==4 and f[3].degree()==0 for f in polys[:2])

    HW = H(R,K,x)
    # Rebuild the archived m0 pencil independently before the h reparameterization.
    oldm = []
    for i in range(3):
        Ui = rstar*us[i]
        Wval = rstar*(us[0]*c[i]-us[i]*c[0])
        oldm.append(HW.add(HW.const(R([Wval/(rstar*us[0])])),
                           HW.scale(HW.h,Ui/(rstar*us[0]))))
    oldf,_ = inverse_cubics(HW,HW.const(R([b0])),tuple(oldm))
    assert tuple("".join(sw(c[0]) if not c.is_zero() else "00000000" for c in f)
                 for f in oldf[:2]) == (OLD2,OLD1)
    oldpar = HW.add(HW.const(R([c[0]])),HW.scale(HW.h,us[0]))
    f2,f1 = polys[:2]
    for fa,fb in zip(oldf[:2],(f2,f1),strict=True):
        assert HW.compose(fa,oldpar) == HW.reduct(fb)
    assert HW.gcd(HW.reduct(f2),HW.reduct(f1)) == HW.int(1)
    Hpoly = bezout(f2,f1)
    assert 0 <= Hpoly.degree() <= 9 and (Hpoly%x) != kz
    print("fixed q0 compensated affine cubics, nonzero old section",sw(dd[0]),sw(d2),
          sw(b0),sw(rstar),flush=True)
    print("actual z projection degree",Hpoly.degree(),"wire",show(Hpoly),flush=True)
    if Hpoly.degree()==0:
        print("EMPTY fixed paid q0 Delta-unit orbit by necessary projection",flush=True)
        return
    assert Hpoly.degree()<P
    sf = pexact(Hpoly,Hpoly.gcd(Hpoly.derivative()))
    sf = sf*(one/sf[sf.degree()])
    assert sf.is_monic() and sf.gcd(sf.derivative()).is_one()
    lc,factors = sf.factor()
    assert lc == one and len(factors)<=9
    factors = sorted(factors,key=lambda pair:(pair[0].degree(),show(pair[0])))
    _KEEP.extend((sf,factors))
    back = ko
    for zf,e in factors:
        assert int(e)==1 and zf.gcd(back).is_one() and (zf%x)!=kz
        check_irred(zf,x,ko)
        back = back*zf
    assert back == sf and sum(zf.degree() for zf,_ in factors) == sf.degree()
    rows = tuple(((coeff(a,0,zero),coeff(a,1,zero)),(coeff(b,0,zero),coeff(b,1,zero)))
                 for a,b in zip(u,v,strict=True))
    surviving = 0
    for zf,_ in factors:
        order,rem = 0,Hpoly
        while (rem%zf).is_zero():
            rem = pexact(rem,zf)
            order += 1
            assert order*zf.degree()<=9
        assert order and rem.degree()>=0
        surviving += zf.degree()*fibre(H(R,K,zf),x%zf,zf,order,polys,b,m,aux,
                                      rstar,d2,rows,show)
    assert 0 <= surviving <= 9
    print("necessary geometric z/h pairs on chosen embedding",surviving,
          "whole quartic orbit",4*surviving,flush=True)
    if surviving == 0:
        print("EMPTY fixed paid q0 Delta-unit orbit by genuine inverse/reverse",flush=True)
    else:
        print("OPEN fixed q0 Delta-unit support, no actual tableau lift",flush=True)

if __name__ == "__main__":
    main()
    sys.stdout.flush()
    sys.stderr.flush()
    os._exit(0)
