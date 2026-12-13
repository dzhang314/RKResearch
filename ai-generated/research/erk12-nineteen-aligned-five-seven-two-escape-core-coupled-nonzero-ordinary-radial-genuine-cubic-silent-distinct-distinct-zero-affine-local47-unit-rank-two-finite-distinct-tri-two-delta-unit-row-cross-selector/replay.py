"""Held TRI2 only: exact split, literal ninth pivot and finite Bezout row crosses."""
from ast import literal_eval
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import os
import resource
import signal
import sys

P = 47
D = (21,3,29,45,21,1)
LEDGER = "96f46b18a7543b1a0f7b12c96cb532f03f1619ea29844a2f45aa6688ff3ae0e3"
PINS = [
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-delta-unit-ninth-pivot-quotient-plan",
        "484afbb102c1704b0deab86ac6b7eeb72631663a23c43cae4907f0b1d9dc937f"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-t32-delta-unit-literal-ninth-pivot-selector",
        "3a17c965d7abead7f30e0b6a56c0b762108d33f5a1f5af8d5f164dd5a2fda4d4"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-q0-delta-unit-two-cubic-selector",
        "678905852257a620eb9dc96733b68d626aec2f2390a464377a96c6919c4905e8"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-delta-drop-degree-five-quotient-selector",
        "c4763e7d7e291acacc714f04ecb83df5bab9e9c9766a045bec16b35a86a890ae"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-delta-drop-degree-1642-quotient-selector",
        "fdcd07bb4b0f41564537e6a0b77f3a3e16dfcc1654c119c666906bef39f7310f"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-delta-drop-high-minor-remainder-selector",
        "8c2d0f9fa7fa17c3a7c81bf7bd853139abc8c9042145225394601998100dc5d8"
    ]
]
FILES = {
    "tri": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-guarded-rank-zero-triangular-preprocessing/receipt.txt",
        "c6e36f2517137b9b4a8c2475cae232faeea52dbea825667146a67fe3de6ed90e"
    ],
    "block": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-delta-drop-degree-five-quotient-selector/receipt.txt",
        "00b0812c4f554ece91494b61b6fa31292f36d9d6ed5d85723f4d29e2e334123c"
    ],
    "quo": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-delta-drop-high-minor-remainder-selector/receipt.txt",
        "eb8ff93cd37c5cd380653418600be15c2b00c8a126e1d75b6a2aa519187b9774"
    ],
    "setup": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-delta-drop-degree-1642-quotient-selector/replay.py",
        "ed66b014fa115254a0936be7312778dbdad2841d4280e0e944b0ea4aba98bd1a"
    ],
    "inverse": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-q0-delta-unit-two-cubic-selector/replay.py",
        "b00bbca1f68df5b243788e579452bf1c5c75708ad6d4d6738dbc1a218da61fed"
    ],
    "t32": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-t32-delta-unit-literal-ninth-pivot-selector/replay.py",
        "23de389ed6f8a171c7ee6d348b7272cb913596cbbd60d00f8894e09957a33dcf"
    ],
    "t32receipt": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-t32-delta-unit-literal-ninth-pivot-selector/receipt.txt",
        "3f6d0388029e43a335deb51ce6f4c13945e7cc00b75b66049d2e12853131879f"
    ]
}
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

def kernels(data,tr,quo):
    src = data["t32"]
    start,end = "def section(src,lo,hi):\n","def main():\n"
    assert src.count(start)==src.count(end)==1
    rest = src.split(start,1)[1]
    assert end in rest
    unit = start+rest.split(end,1)[0]
    typed = "    r = E.const(C([0,1]))\n"
    assert unit.count(typed)==1
    unit = unit.replace(typed,"    r = E.const(C([K(0),K(1)]))\n")
    env = dict(globals())
    exec(compile(unit,"verified-fixed-t32-kernels-typed-field-generator","exec"),env)
    data0,alg = env["shared"](data,tr,quo)
    return data0,alg,env["raw_cubics"],env["pad"],env["fibre"]

def factors(f,R,K,d,wire,limit,modpow):
    z,o,x = R([K(0)]),R([K(1)]),R([K(0),K(1)])
    assert 0 <= f.degree() <= limit and f.is_monic() and f.gcd(f.derivative())==o
    if f==o:
        return ()
    lc,fac = f.factor()
    assert (int(lc)==1 if d==1 else lc==K(1))
    fac = sorted(fac,key=lambda row:(row[0].degree(),wire(row[0])))
    total = o
    for g,e in fac:
        n = g.degree()
        assert int(e)==1 and 1 <= n <= limit and g.is_monic() and g.gcd(total)==o
        a = x%g
        powers = [a]
        for _ in range(n):
            powers.append(modpow(powers[-1],P**d,g,o))
        assert powers[-1] == a
        for j in (2,3,5,7,11,13,17):
            if n%j==0:
                assert g.gcd(powers[n//j]-a)==o
        total = total*g
    assert total==f and sum(g.degree() for g,_ in fac)==f.degree()
    return tuple(g for g,_ in fac)

def multiplicity(q,J,exact):
    v,n = q,0
    while (v%J).is_zero():
        v = exact(v,J)
        n += 1
        assert n*J.degree()<=18
    assert n and not v.is_zero()
    return n

def matrix(f,g):
    assert len(f)==len(g)==4
    def c(i,j): return f[i]*g[j]-g[i]*f[j]
    a,b,c0,d,e,f0 = c(1,0),c(2,0),c(3,0),c(2,1),c(3,1),c(3,2)
    return ((a,b,c0),(b,d+c0,e),(c0,e,f0))

def cross(v,w,mod):
    a,b,c = v
    d,e,f = w
    return ((b*f-c*e)%mod,(c*d-a*f)%mod,(a*e-b*d)%mod)

def direct(alg,R,K,s,w,delta,U,V,raw,M,wire):
    """Checked finite rank-two representative in a possibly split r algebra."""
    z,o = R([K(0)]),R([K(1)])
    exact,H = alg["pexact"],alg["H"]
    assert s.degree()>0 and s.gcd(s.derivative())==o and s.gcd(delta)==s.gcd(w[0])==o
    old = s
    relation = w[0]*w[2]-w[1]*w[1]
    s = s.gcd(relation)
    print("finite rank-two support before/after parabola",old.degree(),s.degree(),flush=True)
    if s==o:
        return o

    def rd(p): return p%s
    def mm(a,b): return rd(rd(a)*rd(b))
    def pp(a,n):
        out = o
        for _ in range(n):
            out = mm(out,a)
        return out
    def rf(f,x):
        out = z
        for c in reversed(f):
            out = rd(out*x+c)
        return out
    def inv(x):
        assert s.gcd(x)==o
        return H(R,K,s).invbase(x)

    b = mm(w[1],inv(w[0]))
    b2 = mm(b,b)
    assert mm(w[0],b2)==rd(w[2])
    assert all(rd(a1+mm(a2,b)+mm(a3,b2)).is_zero() for a1,a2,a3 in M)
    ivd = inv(delta)
    m = tuple(mm(ivd,rd(mm(u,b)+v)) for u,v in zip(U,V,strict=True))
    assert all(mm(delta,m[j])==rd(mm(U[j],b)+V[j]) for j in range(3))
    E = H(R,K,s)
    values,aux = alg["inverse_cubics"](E,E.const(b),tuple(E.const(x) for x in m))
    assert all(len(f)<=1 for f in (*values,*aux))
    f2,f1,j3 = (f[0] if f else z for f in values)
    assert (mm(pp(delta,3),f2),mm(pp(delta,3),j3)) == tuple(rf(f,b) for f in raw)
    s = s.gcd(f2).gcd(f1).gcd(j3)
    print("finite rank-two true original cubics degree",s.degree(),flush=True)
    if s==o:
        return o

    k,a,CC,alpha,beta = (f[0] if f else z for f in aux)
    SN = rd(beta-D[4]*alpha)
    PN = rd(mm(a,beta)+mm(D[3]-m[2],alpha))
    KN = rd(alpha-SN+PN)
    JN = rd(2*alpha-SN)
    QN = rd(mm(JN,JN)-4*mm(alpha,KN))
    Kap = rd(mm(k,PN)-D[0]*(mm(a,alpha)-SN))
    guard = pp(alpha,1)
    for v in (Kap,KN,QN):
        guard = mm(guard,v)
    s = exact(s,s.gcd(guard))
    print("finite rank-two paid inverse/reflected units degree",s.degree(),flush=True)
    if s==o:
        return o

    # Check the complete original inverse polynomial after clearing alpha.
    Ln = (k,m[1],m[2],b,o)
    qn = (PN,-SN,alpha)
    check = [z for _ in range(7)]
    for i,x in enumerate(Ln):
        for j,y in enumerate(qn):
            check[i+j] = rd(check[i+j]+mm(x,y))
    for i,c in enumerate(D):
        check[i] = rd(check[i]-c*(mm(a,alpha)-SN))
        check[i+1] = rd(check[i+1]-c*alpha)
    assert check[0]==rd(Kap) and all(x.is_zero() for x in check[1:])
    assert all(s.gcd(t)==o for t in (alpha,Kap,KN,QN))

    d = rd(b-22)
    J2,aK = mm(JN,JN),mm(alpha,KN)
    AN = rd(mm(mm(d,QN),6*J2-4*aK)+mm(mm(JN,KN),6*J2-22*aK))
    BN = rd(-5*(mm(KN,J2-3*aK)+mm(mm(d,JN),QN)))
    N = rd(mm(AN,AN)+mm(JN,mm(AN,BN))+mm(aK,mm(BN,BN)))
    left = s.gcd(N)
    bad = left.gcd(BN)
    if bad!=o:
        assert (AN%bad).is_zero()
        print("OPEN finite rank-two simultaneous reverse zeros r",wire(bad),flush=True)
    s = exact(left,bad)
    if s!=o:
        ia = inv(alpha)
        rho = -mm(mm(AN,inv(BN)),ia)
        y = rd(mm(JN,ia)-rho)
        assert mm(mm(rho,y),alpha)==rd(KN)
        assert all(s.gcd(t)==o for t in (rho,y,rho-y,rf(D,rho),rf(D,y)))
        term = rd(6*mm(y,y)-15*mm(y,rho)+10*mm(rho,rho))
        assert mm(pp(rho,5),rf(D,y))==mm(mm(pp(y,3),term),rf(D,rho))
        print("OPEN finite rank-two original reverse r,b,rho,y",
              wire(s),wire(rd(b)),wire(rd(rho)),wire(y),flush=True)
    kept = s*bad
    assert (old%kept).is_zero() and s.gcd(bad)==o
    print("finite rank-two original reverse retained degree",kept.degree(),flush=True)
    return kept

def branch(alg,rawfun,pad,fibre,C,K,d,lift,wire,Delta,U0,V0,compared):
    z,o,x = C([K(0)]),C([K(1)]),C([K(0),K(1)])
    Wt = alg["H"](C,K)
    exact,modpow = alg["pexact"],alg["modpow"]
    def at(q): return C([lift(a) for a in q])
    delta = at(Delta)
    U,V = tuple(map(at,U0)),tuple(map(at,V0))
    assert all(t.degree()<=2 for t in (delta,*U,*V))
    if delta.degree()!=2:
        print("OPEN evaluated Delta degree drop",delta.degree(),wire(delta),flush=True)
        return True,0,compared
    raw = rawfun(Wt,delta,U,V)
    f,g = tuple(pad(k,z) for k in raw)
    M = matrix(f,g)
    rawR = alg["bezout"](f,g)
    (a,b,c),(e,f0,g0),(h,i,j) = M
    assert rawR == -(a*(f0*j-g0*i)-b*(e*j-g0*h)+c*(e*i-f0*h))
    assert rawR.degree()<=36
    N = exact(rawR,delta**9)
    assert N.degree()<=18 and N*(delta**9)==rawR
    print("evaluated Delta",wire(delta),"raw actual b degrees",tuple(len(p)-1 for p in raw),
          "raw/divided r degrees",rawR.degree(),N.degree(),"divided wire",wire(N),flush=True)

    DS = delta*(K(1)/delta[2])
    def norm(p):
        p = p%DS
        a,b = (p[i] if i<=p.degree() else K(0) for i in (0,1))
        return a*a-DS[1]*a*b+DS[0]*b*b
    n0,n2 = norm(U[0]),norm(U[2])
    print("U0,U2 coefficient norms",wire(C([n0])),wire(C([n2])),flush=True)
    if n0!=K(0) and n2!=K(0):
        Hq = alg["H"](C,K,DS)
        c = (-V[0]*Hq.invbase(U[0]))%DS
        a = tuple(exact(u*c+v,delta) for u,v in zip(U,V,strict=True))
        assert c.degree()<=1 and all(f.degree()<=1 for f in a)
        b = alg["trim"]((c,delta))
        m = tuple(alg["trim"]((a0,u0)) for a0,u0 in zip(a,U,strict=True))
        (f2,_,j3),_ = alg["inverse_cubics"](Wt,b,m)
        assert alg["bezout"](pad(f2,z),pad(j3,z))==N
        print("independent compensated coefficient comparison MATCH",flush=True)
    else:
        print("coefficient norm exception; literal Delta quotient retained",flush=True)
    if N.is_zero():
        print("OPEN identically zero r projection in this scale component",flush=True)
        return True,0,compared

    s = exact(N,N.gcd(N.derivative()))
    s = s*(K(1)/s[s.degree()])
    s0 = exact(s,s.gcd(delta))
    assert s0.is_monic() and s0.gcd(s0.derivative())==s0.gcd(delta)==o
    print("r squarefree/physical degrees",s.degree(),s0.degree(),
          "removed definite Delta",wire(exact(s,s0)),flush=True)
    if s0==o:
        return False,0,compared
    assert (rawR%s0).is_zero()
    allcross = tuple(cross(M[i],M[j],s0) for i,j in combinations(range(3),2))
    rest,total,survivors = s0,o,0
    for i,w in enumerate(allcross):
        pending = rest.gcd(w[0])
        chosen = exact(rest,pending)
        rest = pending
        total = total*chosen
        if chosen==o:
            continue
        print("finite Bezout row-cross class",i,"pair support degree",chosen.degree(),flush=True)
        paid = direct(alg,C,K,chosen,w,delta,U,V,raw,M,wire)
        survivors += paid.degree()
        if not compared:
            small = chosen.gcd(modpow(x,P**(2*d),chosen,o)-x)
            if small!=o:
                short = factors(small,C,K,d,wire,18,modpow)
                assert all(1<=j.degree()<=2 for j in short)
                J = short[0]
                expected = int((paid%J).is_zero())
                observed = fibre(alg,C,K,J,multiplicity(N,J,exact),delta,U,V,raw,wire)
                assert expected==observed
                print("single finite row-cross versus full b-gcd comparison",
                      J.degree(),wire(J),expected,observed,flush=True)
                compared = True
    assert all((w[0]%rest).is_zero() for w in allcross)
    low = rest
    for w in allcross:
        for a in w:
            low = low.gcd(a)
    not_finite = exact(rest,low)
    assert total*not_finite*low==s0 and total.gcd(rest)==o and not_finite.gcd(low)==o
    proof = not_finite
    for w in allcross:
        for a in w:
            proof = proof.gcd(a)
            assert (a%low).is_zero()
    assert proof==o
    print("row-cross accounting, eligible finite branch / zero-first rank-two / rank at most one",
          total.degree(),not_finite.degree(),low.degree(),flush=True)
    for J in factors(low,C,K,d,wire,18,modpow):
        order = multiplicity(N,J,exact)
        survivors += J.degree()*fibre(alg,C,K,J,order,delta,U,V,raw,wire)
    assert 0<=survivors<=18
    return False,survivors,compared

def main():
    assert __debug__ and len(sys.argv)<=2
    cap(resource.RLIMIT_AS,1024**3)
    cap(resource.RLIMIT_CPU,18)
    cap(resource.RLIMIT_FSIZE,24*1024)
    signal.signal(signal.SIGALRM,timeout)
    signal.setitimer(signal.ITIMER_REAL,20)
    root = Path(sys.argv[1]) if len(sys.argv)==2 else Path(__file__).resolve().parent.parent
    for sl,h in PINS:
        folder = root/sl
        for ln in checked(folder/"SHA256SUMS",h).decode("ascii").splitlines():
            h,n = ln.split("  ",1)
            assert Path(n).name==n
            checked(folder/n,h)
    data = {key:checked(root/n,h).decode("ascii") for key,(n,h) in FILES.items()}
    tri,quo,block,old = (data[k].splitlines() for k in ("tri","quo","block","t32receipt"))
    assert tri[-1] == "READY guarded triangular preprocessing only "+LEDGER
    rec = [s for s in tri if s.startswith(("BASE ","TRIPLES ","TRI "))]
    assert len(rec)==7 and sha256("".join(s+"\n" for s in rec).encode("ascii")).hexdigest()==LEDGER
    assert len(rec[3].split())==5 and rec[3].split()[:4]==["TRI","5","2","12150c121401"]
    assert "Delta branch (quadratic,linear,nonzero constant,identically zero) ((5, '12150c121401'), (0, '01'), (0, '01'), (0, '01'))" in block
    assert block[-1]=="EMPTY restricted degree-five block by genuine divided projection"
    assert old[-1]=="EMPTY paid T=32 Delta-unit by original inverse/ordered reverse"
    tag,x = rec[1].split()
    tr = bytes.fromhex(x)
    assert tag=="TRIPLES" and len(tr)==324 and all(x<P for x in tr)
    (C,z,o,T,Delta,U,V,W,wire,exact),alg,rawfun,pad,fibre = kernels(data,tr,quo)
    from flint import fmpz_mod_ctx,fq_default_ctx,fq_default_poly_ctx
    F = fmpz_mod_ctx(P)
    q = C(list(bytes.fromhex("12150c121401")))
    q0 = C([10,16,28,7,1])
    q2 = (T+9)*(T+14)*C([45,23,1])
    assert q.degree()==5 and q.is_monic() and q.gcd(q.derivative()).is_one()
    assert q.gcd(q0*q2*(T-5)*(T-32)).is_one()
    assert D == tuple((x*pow(132,-1,P))%P for x in (-1,20,-120,300,-330,132))
    def evalD(x):
        ans = z
        for t in reversed(D):
            ans = ans*x+t
        return ans
    assert (evalD(T)+evalD(o-T)).is_zero()
    Qs = factors(q,C,F,1,wire,5,alg["modpow"])
    assert sum(u.degree() for u in Qs)==5
    print("fixed TRI2 scale modulus split",tuple((u.degree(),wire(u)) for u in Qs),flush=True)
    compared = False
    finite,open_scales = 0,0
    for Q in Qs:
        d = Q.degree()
        print("fixed scale field",d,wire(Q),flush=True)
        if d==1:
            R,K = C,F
            def lift(u):
                v = u%Q
                return K(0 if v.is_zero() else int(v[0]))
            def kw(v):
                return bytes([int(v)%P])
        else:
            K = fq_default_ctx(modulus=Q,var="a",fq_type="FQ_NMOD")
            R = fq_default_poly_ctx(K)
            assert K.gen()**(P**d)==K.gen()
            def lift(u):
                v = u%Q
                return K(0) if v.is_zero() else K([int(x)%P for x in v.coeffs()])
            def kw(v):
                s = bytes(int(x)%P for x in v.to_list())
                assert len(s)<=d
                return s.ljust(d,b"\0")
        def rwire(p):
            return "".join(kw(c).hex() for c in p.coeffs()) if not p.is_zero() else "-"
        _KEEP.extend((Q,R,K))
        open_whole,n,compared = branch(alg,rawfun,pad,fibre,R,K,d,lift,rwire,Delta,U,V,compared)
        if open_whole:
            open_scales += d
        finite += d*n
    assert 0<=open_scales<=5 and 0<=finite<=18*(5-open_scales)
    if not compared:
        print("no degree-at-most-two finite-row-cross comparison factor present",flush=True)
    print("TRI2 only: whole OPEN scales / finite necessary geometric r,b pairs",open_scales,finite,flush=True)
    if open_scales or finite:
        print("OPEN fixed TRI2 Delta-unit residue support only; no real lift",flush=True)
    else:
        print("EMPTY fixed paid TRI2 Delta-unit support by original inverse and reverse",flush=True)

if __name__ == "__main__":
    main()
    sys.stdout.flush()
    sys.stderr.flush()
    os._exit(0)
