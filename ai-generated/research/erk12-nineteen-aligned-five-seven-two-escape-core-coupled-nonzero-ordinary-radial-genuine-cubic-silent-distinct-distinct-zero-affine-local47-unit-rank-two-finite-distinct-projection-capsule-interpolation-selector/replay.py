"""Held projection only: same raw interpolation path for TRI2 or TRI1641."""
from ast import literal_eval
from hashlib import sha256
from pathlib import Path
import os
import resource
import signal
import sys

P = 47
D = (21,3,29,45,21,1)
LEDGER = "96f46b18a7543b1a0f7b12c96cb532f03f1619ea29844a2f45aa6688ff3ae0e3"
BIG_PRE = "3143266d4a6253dde9d384409dc9032e488e834cdf4ce8220432660df228ddc9"
BIG = "34a2adeeea51afd6e7448e1ce7bc79093541d6ad2f071e991ee5bafa522e8c18"
PINS = [
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-inverse-degree-twelve-factor",
        "efc702946ad7b8d9eb5c57c7145573a60342fbf95f404d71c77909f715bb9897"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-tri-two-delta-unit-row-cross-selector",
        "0134189a6f84e564afaa2d87fddca8de7aadc24aa90dd1fb8d15e3bf316ce695"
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
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-delta-drop-degree-1642-quotient-selector",
        "fdcd07bb4b0f41564537e6a0b77f3a3e16dfcc1654c119c666906bef39f7310f"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-delta-drop-high-minor-remainder-selector",
        "8c2d0f9fa7fa17c3a7c81bf7bd853139abc8c9042145225394601998100dc5d8"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-delta-unit-ninth-pivot-quotient-plan",
        "484afbb102c1704b0deab86ac6b7eeb72631663a23c43cae4907f0b1d9dc937f"
    ],
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-tri3-h13-delta-unit-row-cross-selector",
        "928ad192a571eb58156e946d63504d0440a0447712a7000e5325cb13928edbc2"
    ]
]
FILES = {
    "tri": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-guarded-rank-zero-triangular-preprocessing/receipt.txt",
        "c6e36f2517137b9b4a8c2475cae232faeea52dbea825667146a67fe3de6ed90e"
    ],
    "q12receipt": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-inverse-degree-twelve-factor/receipt.txt",
        "c87f6d61032002736b07a061765c0374c7870afeaa44ecd33889a6a3709bdd79"
    ],
    "smallreceipt": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-tri-two-delta-unit-row-cross-selector/receipt.txt",
        "5f125465f992ec46928da2fff0f63443c8168def1da0a98f9b6f4c62ac087340"
    ],
    "t32": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-t32-delta-unit-literal-ninth-pivot-selector/replay.py",
        "23de389ed6f8a171c7ee6d348b7272cb913596cbbd60d00f8894e09957a33dcf"
    ],
    "inverse": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-q0-delta-unit-two-cubic-selector/replay.py",
        "b00bbca1f68df5b243788e579452bf1c5c75708ad6d4d6738dbc1a218da61fed"
    ],
    "setup": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-delta-drop-degree-1642-quotient-selector/replay.py",
        "ed66b014fa115254a0936be7312778dbdad2841d4280e0e944b0ea4aba98bd1a"
    ],
    "bigger": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-delta-drop-degree-1642-quotient-selector/receipt.txt",
        "fc3bb3a28ffc6471cb2832b946a1a1f84981a02cd445b9e623502448c843a182"
    ],
    "quo": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-delta-drop-high-minor-remainder-selector/receipt.txt",
        "eb8ff93cd37c5cd380653418600be15c2b00c8a126e1d75b6a2aa519187b9774"
    ],
    "residual": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-tri3-h13-delta-unit-row-cross-selector/receipt.txt",
        "863e2ac2cd23202300353c4a064b01f5858c29b28f993ac36cf710a5acb66f0a"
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
    raise SystemExit("OPEN held projection resource limit")

def checked(path,digest):
    global incoming
    with path.open("rb") as src:
        out = src.read(512*1024-incoming+1)
    incoming += len(out)
    assert incoming <= 512*1024 and sha256(out).hexdigest() == digest,path
    return out

def shared_kernels(data,tr,quo):
    src = data["t32"]
    lo,hi = "def section(src,lo,hi):\n","def pad(f,z):\n"
    assert src.count(lo)==src.count(hi)==1
    tail = src.split(lo,1)[1]
    assert hi in tail
    unit = lo+tail.split(hi,1)[0]
    # These are T-polynomial coefficients at a fixed r interpolation node, not
    # the r-polynomial coefficients returned in T32. Expose the same B and Psi.
    changes = (
        ("    F2 = add(mul(de,mul(B,B)),mul(A,sub(mul(de,f2low),mul(P2,P2))))\n",
         "    Psi = sub(mul(de,f2low),mul(P2,P2))\n"
         "    F2 = add(mul(de,mul(B,B)),mul(A,Psi))\n"),
        ("assert all(len(f)<=4 and all(c.degree()<=6 for c in f) for f in (F2,J3))",
         "assert all(len(f)<=4 and all(c.degree()<=33 for c in f) for f in (F2,J3))"),
        ("    return F2,J3\n","    return F2,J3,B,Psi\n"),
    )
    for before,after in changes:
        assert unit.count(before)==1
        unit = unit.replace(before,after)
    env = dict(globals())
    exec(compile(unit,"verified-raw-cubic-kernel-with-T-coordinate-degree","exec"),env)
    coeff,alg = env["shared"](data,tr,quo)
    return coeff,alg["H"],env["raw_cubics"]

def trim(a):
    a = list(a)
    while a and a[-1].is_zero():
        a.pop()
    return tuple(a)

class Scalar:
    """Prime-field T polynomials modulo an actual squarefree scale factor."""
    def __init__(self,C,q,stats):
        self.C,self.q,self.st = C,q,stats
        self.z,self.o = C([0]),C([1])
        assert q.degree()>=1 and q.is_monic()

    def charge(self,n):
        self.st["scalar_mul_bound"] += n
        self.st["weighted_charge"] += n*self.q.degree()
        assert self.st["scalar_mul_bound"]<=160000
        assert self.st["weighted_charge"]<=15000*self.st["base_degree"]

    def mul(self,a,b):
        self.charge(1)
        return (a*b)%self.q

    def inv(self,a):
        q = self.q
        a = a%q
        assert a.gcd(q).is_one()
        self.st["scalar_unit_inversions"] += 1
        a0,a1,b0,b1 = q,a,self.z,self.o
        while not a1.is_zero():
            u,v = divmod(a0,a1)
            a0,a1,b0,b1 = a1,v,b1,b0-u*b1
        assert a0.degree()==0 and int(a0[0])!=0
        ans = (b0*pow(int(a0[0]),-1,P))%q
        assert self.mul(a,ans)==self.o
        return ans

    def reduct(self,p):
        return trim(c%self.q for c in p)

    def pscale(self,p,a):
        return trim(self.mul(c,a) for c in p)

    def pmul(self,p,r):
        if not p or not r:
            return ()
        a = [self.z]*(len(p)+len(r)-1)
        for i,c in enumerate(p):
            for j,d in enumerate(r):
                if not c.is_zero() and not d.is_zero():
                    a[i+j] = a[i+j]+self.mul(c,d)
        return trim(a)

    def power(self,p,n):
        out=(self.o,)
        while n:
            if n&1:
                out=self.pmul(out,p)
            n>>=1
            if n:
                p=self.pmul(p,p)
        return out

    def pd(self,p,r):
        assert r
        v=list(p)
        assert r[-1].gcd(self.q).is_one()
        iv = self.o if r[-1].is_one() else self.inv(r[-1])
        a = [self.z]*max(0,len(p)-len(r)+1)
        for j in reversed(range(len(a))):
            x = v[j+len(r)-1]
            if x.is_zero():
                continue
            x = x if iv.is_one() else self.mul(x,iv)
            a[j] = x
            for i,c in enumerate(r):
                v[j+i] = v[j+i]-self.mul(c,x)
        assert all(x.is_zero() for x in v[len(r)-1:])
        return trim(a),trim(v[:len(r)-1])

    def exact(self,p,r):
        a,b = self.pd(p,r)
        assert not b and self.pmul(a,r)==p
        return a

def numeval(p,x,z):
    v=z
    for u in reversed(p):
        v=v*x+u
    return v

def interpolate(vals,z):
    # Newton at consecutive prime-field nodes 0,1,...,m-1; no inverse in B.
    a = list(vals)
    for j in range(1,len(a)):
        inv = pow(j,-1,P)
        for i in reversed(range(j,len(a))):
            a[i] = (a[i]-a[i-1])*inv
    v=()
    for i in reversed(range(len(a))):
        nxt=[z]*(len(v)+1)
        nxt[0]=a[i]
        for j,c in enumerate(v):
            nxt[j]=nxt[j]-i*c
            nxt[j+1]=nxt[j+1]+c
        v=trim(nxt)
    return v

def pad(f,n,z):
    assert len(f)<=n
    return f+(z,)*(n-len(f))

def sample_nodes(B,H,F,raw,Delta,U,V):
    class Counted(H):
        def mul(self,a,b):
            B.charge(len(a)*len(b))
            return super().mul(a,b)
        def scale(self,a,c):
            if c.degree()>0:
                B.charge(len(a))
            return super().scale(a,c)
    H0 = Counted(B.C,F,B.q)
    inputs = (Delta,*U,*V)

    def eval_node(r):
        delta,*v = (numeval(f,r,B.z)%B.q for f in inputs)
        u,w = v[:3],v[3:]
        FF,GG,BB,PP = raw(H0,delta,u,w)
        f,g = pad(FF,4,B.z),pad(GG,4,B.z)
        m = B.mul
        def c(i,j):
            return m(f[i],g[j])-m(g[i],f[j])
        a,b,c0,d,e,f0 = c(1,0),c(2,0),c(3,0),c(2,1),c(3,1),c(3,2)
        d=d+c0
        R0 = -(m(a,m(d,f0)-m(e,e))-m(b,m(b,f0)-m(e,c0))+m(c0,m(b,e)-m(d,c0)))
        bet,psi = pad(BB,3,B.z),pad(PP,3,B.z)
        u2 = u[2]
        assert bet[2]==u2 and psi[2]==-m(u2,u2)
        c10 = m(psi[1],bet[0])-m(bet[1],psi[0])
        c20 = m(psi[2],bet[0])-m(bet[2],psi[0])
        x = -m(u2,bet[0])-psi[0]
        y = -m(u2,bet[1])-psi[1]
        assert c20 == m(u2,x)
        assert m(psi[2],bet[1])-m(bet[2],psi[1]) == m(u2,y)
        E0 = -(m(c10,y)-m(c20,x))
        return (R0,E0,a,b,c0,d,e,f0)

    vals = tuple(eval_node(i) for i in range(38))
    lengths = (37,11,13,13,13,13,13,13)
    polys = tuple(interpolate([t[j] for t in vals[:width]],B.z) for j,width in enumerate(lengths))
    assert all(len(f)<=d for f,d in zip(polys,lengths,strict=True))
    assert all(numeval(f,i,B.z)==v for i,row in enumerate(vals)
               for f,v in zip(polys,row,strict=True))
    return polys

def exact_scalar(q,g):
    p,r=divmod(q,g)
    assert r.is_zero() and p*g==q and p.gcd(g).is_one()
    return p

def bits(q,c):
    bad=q.gcd(c)
    good=exact_scalar(q,bad)
    rows=tuple((u,ok) for u,ok in ((good,True),(bad,False)) if u.degree()>0)
    return rows

def degrees(q,p):
    rest=q
    for d in reversed(range(len(p))):
        if rest.is_one():
            break
        chosen=rest.gcd(p[d])
        good=exact_scalar(rest,chosen)
        rest=chosen
        if good.degree()>0:
            yield good,d
    if rest.degree()>0:
        yield rest,-1

def quadnorm(B,f,delta):
    ds = B.pscale(delta,B.inv(delta[2]))
    assert ds[-1].is_one() and len(ds)==3
    _,v = B.pd(f,ds)
    a,b = pad(v,2,B.z)
    m=B.mul
    return m(a,a)-m(ds[1],m(a,b))+m(ds[0],m(b,b))

def part_product(q,parts,o):
    p=o
    for t in parts:
        assert p.gcd(t).is_one()
        p=p*t
    assert p==q

def audit_small(C,R,norm0,norm2,old,q):
    lines=old.splitlines()
    assert lines[-1]=="EMPTY fixed paid TRI2 Delta-unit support by original inverse and reverse"
    tag="fixed TRI2 scale modulus split "
    assert lines[0].startswith(tag)
    records=literal_eval(lines[0][len(tag):])
    assert records==((1,"1301"),(1,"2c01"),(3,"110b0401"))
    factors=[]
    for d,w in records:
        J=C(list(bytes.fromhex(w)))
        assert J.degree()==d and J.is_irreducible()
        factors.append(J)
        i=lines.index(f"fixed scale field {d} {w}")
        gold=lines[i+1].split()
        assert gold[-2]=="wire" and gold[-6:-2]==["degrees","36","18","divided"]
        def bw(t):
            a=bytes(int(x)%P for x in (t%J).coeffs())
            assert len(a)<=d
            return a.ljust(d,b"\0")
        assert b"".join(bw(c) for c in R).hex()==gold[-1]
        assert tuple(bw(c).hex() for c in (norm0,norm2))==tuple(lines[i+2].split()[-2:])
    part_product(q,factors,C([1]))
    print("TRI2 same-path check: all 1+1+3 field R coefficients and both coefficient norms match",flush=True)

def capsule(rows,q,mode):
    width=q.degree()
    total=bytearray()
    meta=[]
    for label,arity,p in rows:
        assert len(p)<=arity
        wire=bytearray()
        for i in range(arity):
            raw=bytes(int(x)%P for x in p[i].coeffs()) if i<len(p) else b""
            assert len(raw)<=width
            wire.extend(raw.ljust(width,b"\0"))
        total.extend(wire)
        meta.append((label,arity,bytes(wire)))
    assert len(total)==104*width and len(total)<=170664
    print("CAPSULE v1",mode,width,"bytes",len(total),"sha256",sha256(total).hexdigest(),flush=True)
    for label,n,data in meta:
        print("COEFFICIENTS",label,n,sha256(data).hexdigest(),data.hex(),flush=True)

def main():
    assert __debug__ and 2<=len(sys.argv)<=3 and sys.argv[1] in ("tri2","tri1641")
    mode=sys.argv[1]
    cap(resource.RLIMIT_AS,1024**3)
    cap(resource.RLIMIT_CPU,65)
    cap(resource.RLIMIT_FSIZE,512*1024)
    signal.signal(signal.SIGALRM,timeout)
    signal.setitimer(signal.ITIMER_REAL,75)
    root=Path(sys.argv[2]) if len(sys.argv)==3 else Path(__file__).resolve().parent.parent
    for slug,digest in PINS:
        folder=root/slug
        for ln in checked(folder/"SHA256SUMS",digest).decode("ascii").splitlines():
            h,n=ln.split("  ",1)
            assert Path(n).name==n
            checked(folder/n,h)
    data={k:checked(root/n,h).decode("ascii") for k,(n,h) in FILES.items()}
    tri,quo,big=(data[k].splitlines() for k in ("tri","quo","bigger"))
    assert tri[-1]=="READY guarded triangular preprocessing only "+LEDGER
    rec=[s for s in tri if s.startswith(("BASE ","TRIPLES ","TRI "))]
    assert len(rec)==7 and sha256("".join(s+"\n" for s in rec).encode("ascii")).hexdigest()==LEDGER
    assert rec[3].split()[:4]==["TRI","5","2","12150c121401"]
    assert rec[2].split()[:3]==["TRI","1642","1"]
    assert f"sha256:{BIG}')" in big[1] and "(1641," in big[1]
    assert data["residual"].splitlines()[-1]=="EMPTY paid TRI3/H13 fixed degree-25 Delta-unit support"
    assert data["q12receipt"].splitlines()[-1]=="exact resultant cross identity, archived 6 lost and 12 genuine-projection supports MATCH"
    tag,x=rec[1].split()
    tr=bytes.fromhex(x)
    assert tag=="TRIPLES" and len(tr)==324 and all(v<P for v in tr)

    (C,z,o,T,Delta,U,V,W,wire,exact),H,raw=shared_kernels(data,tr,quo)
    from flint import fmpz_mod_ctx
    F=fmpz_mod_ctx(P)
    _KEEP.append(F)
    if mode=="tri2":
        q=C([18,21,12,18,20,1])
        assert q.degree()==5 and wire(q)=="12150c121401"
    else:
        literal=bytes.fromhex(rec[2].split()[3])
        assert len(literal)==1643 and sha256(literal).hexdigest()==BIG_PRE
        base=C(list(literal))
        q=exact_scalar(base,T-5)
        assert q.degree()==1641 and sha256(bytes.fromhex(wire(q))).hexdigest()==BIG
    assert q.is_monic() and q.gcd(q.derivative()).is_one()
    q0=C([10,16,28,7,1])
    q2=(T+9)*(T+14)*C([45,23,1])
    qsmall=C([18,21,12,18,20,1])
    assert q.gcd(q0*q2*(T-5)*(T-32)).is_one()
    if mode=="tri1641":
        assert q.gcd(qsmall).is_one() and (q%(T-9)).is_zero()
    stats={"scalar_mul_bound":0,"weighted_charge":0,"scalar_unit_inversions":0,"base_degree":q.degree()}

    d2bad=q.gcd(Delta[2])
    active=exact_scalar(q,d2bad)
    print("phase1",mode,"geometric scale degree",q.degree(),"coefficient d2-zero OPEN degree",d2bad.degree(),
          "active sha256",sha256(bytes.fromhex(wire(active))).hexdigest(),flush=True)
    if not d2bad.is_one():
        print("D2_ZERO_OPEN T-factor",wire(d2bad),flush=True)
    if active.is_one():
        print("OPEN all coefficient d2-zero; no projected algebra",flush=True)
        return
    B=Scalar(C,active,stats)
    delta=B.reduct(Delta)
    assert len(delta)==3 and delta[2].gcd(active)==o
    Rraw,Epre,*M=sample_nodes(B,H,F,raw,Delta,U,V)
    d9,d2=B.power(delta,9),B.power(delta,2)
    assert len(d9)==19 and len(d2)==5
    R=B.exact(Rraw,d9)
    E=B.exact(Epre,d2)
    assert len(R)<=19 and len(E)<=7
    assert all(c.degree()<=99 for c in R) and all(c.degree()<=33 for c in E)
    n0=quadnorm(B,B.reduct(U[0]),delta)
    n2=quadnorm(B,B.reduct(U[2]),delta)
    if mode=="tri2":
        assert active==q
        audit_small(C,R,n0,n2,data["smallreceipt"],q)

    rows=[]
    for sub0,has0 in bits(active,n0):
        for sub2,has2 in bits(sub0,n2):
            for sub9,off9 in bits(sub2,T-9):
                for subR,rd in degrees(sub9,R):
                    for subE,ed in degrees(subR,E):
                        rows.append((subE,has0,has2,off9,rd,ed))
    part_product(active,[t for t,*_ in rows],o)
    assert len(rows)<=256

    for index,(part,b0,b2,off9,rd,ed) in enumerate(rows):
        L=Scalar(C,part,stats)
        u,v=L.reduct(R),L.reduct(E)
        assert (len(u)-1,len(v)-1)==(rd,ed)
        if not u:
            flag,p="OPEN_R_ZERO",()
        elif not b0:
            flag,p="R18_N0_ZERO",u
        elif not v:
            # Over the coefficient-paid field the literal divisibility R=E Q holds.
            raise AssertionError("nonzero R with zero E on a coefficient-paid component")
        else:
            p=L.exact(u,v)
            assert p and len(p)<=13
            flag="Q12"
        if p and len(p)==1:
            flag+="_CONSTANT_NO_FINITE_R"
        bad=part.gcd(quadnorm(L,p,L.reduct(Delta))) if p else part
        print("PART",index,flag,"degree",part.degree(),"coefficient U0,U2,offT9",
              int(b0),int(b2),int(off9),"actual R,E,projection degrees",rd,ed,len(p)-1,
              "Delta-overlap scale degree",bad.degree(),"T-factor",wire(part),
              "Delta-overlap-factor",wire(bad),flush=True)
    print("projection only; no r factoring or inverse/reverse claims; counters",stats,flush=True)
    labels=("B00","B01","B02","B11","B12","B22")
    package=tuple((s,13,t) for s,t in zip(labels,M,strict=True))+(("R23",19,R),("E",7,E))
    capsule(package,active,mode)

if __name__ == "__main__":
    main()
    sys.stdout.flush()
    sys.stderr.flush()
    os._exit(0)
