"""Held projection-capsule consumer; exact native rank and paid reverse gates."""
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
BIG_PRE = "3143266d4a6253dde9d384409dc9032e488e834cdf4ce8220432660df228ddc9"
BIG = "34a2adeeea51afd6e7448e1ce7bc79093541d6ad2f071e991ee5bafa522e8c18"
PINS = [
    [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-projection-capsule-interpolation-selector",
        "b3ca2c1f2de285d2be41d3bc3a663b54851d13760dab49ff8d35083e216aa4ab"
    ],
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
    ]
]
FILES = {
    "tri": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-guarded-rank-zero-triangular-preprocessing/receipt.txt",
        "c6e36f2517137b9b4a8c2475cae232faeea52dbea825667146a67fe3de6ed90e"
    ],
    "phase1": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-projection-capsule-interpolation-selector/replay.py",
        "df70e61a819390202529465b0149013d54081871ccd8777c7e1808b4117eea65"
    ],
    "result": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-projection-capsule-interpolation-selector/RESULT.sha256",
        "f82506daf2772d2406f3750d5edd3c52c7b7f7981adc31364fccce9402921283"
    ],
    "result_proof": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-projection-capsule-interpolation-selector/RESULT.md",
        "923611d98aeb8ad6bb84528af854b35e5501860a7edf4d600e9306a4dd39d191"
    ],
    "compact_small": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-projection-capsule-interpolation-selector/receipt-tri2.txt",
        "df6ab3c28bef5ee35cb0b4d972cbb21aed4cdb241dd1fc5e324369ba40696471"
    ],
    "compact_large": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-projection-capsule-interpolation-selector/receipt-tri1641.txt",
        "8a975b6e75dd5f645bd4c4b51bcf2a193ec82bae0a49458cabc4273a17edb8cc"
    ],
    "tri2full": [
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
    "quo": [
        "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-delta-drop-high-minor-remainder-selector/receipt.txt",
        "eb8ff93cd37c5cd380653418600be15c2b00c8a126e1d75b6a2aa519187b9774"
    ]
}
CAPS = {
    "tri2": ("da98d930854b14c25e24cd98347f74f04cc29d091b04ecf031f0a5624a799952",
             "60e5857443aeb977bb306dd59999f62e738e384ef33271183454a2928ea8b68f",5),
    "tri1641": ("0d68a374c84496ecfd8a2f0809d065f1a1ac96d795458ce24ac781e944e701fc",
                "24d49a6280997de31052c2e68bbb45ae1dd5ad659ee03b40783a9a816729c19a",1641)
}
incoming = 0
_KEEP = []

def cap(kind,limit):
    _,hard = resource.getrlimit(kind)
    if hard != resource.RLIM_INFINITY:
        limit=min(hard,limit)
    resource.setrlimit(kind,(limit,limit))

def timeout(_sig,_frame):
    raise SystemExit("OPEN phase-2 resource limit")

def checked(path,digest):
    global incoming
    with path.open("rb") as src:
        d=src.read(1024*1024-incoming+1)
    incoming+=len(d)
    assert incoming<=1024*1024 and sha256(d).hexdigest()==digest,path
    return d

def section(src,lo,hi):
    assert src.count(lo)==src.count(hi)==1
    tail=src.split(lo,1)[1]
    assert hi in tail
    return lo+tail.split(hi,1)[0]

def library(data,tr,quo):
    src=data["phase1"]
    coeff=section(src,"def shared_kernels(data,tr,quo):\n","def trim(a):\n")
    scalar=section(src,"def trim(a):\n","def audit_small(C,R,norm0,norm2,old,q):\n")
    env=dict(globals())
    exec(compile(coeff+scalar,"verified-phase1-coefficients-and-quotient-arithmetic","exec"),env)
    rows,_,_=env["shared_kernels"](data,tr,quo)
    return rows,env

def load_capsule(path,mode,C):
    digest,combined,width=CAPS[mode]
    lines=checked(path,digest).decode("ascii").splitlines()
    header=[s.split() for s in lines if s.startswith("CAPSULE ")]
    assert header==[["CAPSULE","v1",mode,str(width),"bytes",str(104*width),"sha256",combined]]
    items=[s.split() for s in lines if s.startswith("COEFFICIENTS ")]
    expected=(("B00",13),("B01",13),("B02",13),("B11",13),("B12",13),("B22",13),("R23",19),("E",7))
    assert len(items)==len(expected)
    out=[]; blob=bytearray()
    for item,(label,n) in zip(items,expected,strict=True):
        tag,name,arity,h,s=item
        assert (tag,name,int(arity))==("COEFFICIENTS",label,n)
        b=bytes.fromhex(s)
        assert len(b)==n*width and sha256(b).hexdigest()==h and all(x<P for x in b)
        blob.extend(b)
        out.append(tuple(C(list(b[i:i+width])) for i in range(0,len(b),width)))
    assert sha256(blob).hexdigest()==combined
    return out

class Native:
    """Split the scalar T modulus proactively at nonunit r-leading coefficients."""
    def __init__(self,C,env,mode,degree):
        self.C,self.env,self.mode,self.degree=C,env,mode,degree
        self.z,self.o=C([0]),C([1])
        self.trim=env["trim"]
        self._exact=env["exact_scalar"]
        self.stats={"base_degree":degree,"scalar_mul_bound":0,"weighted_charge":0,
                    "scalar_unit_inversions":0,"euclidean_states":0,"scalar_splits":0}
        stat=self.stats
        weighted=(24000 if mode=="rank" else 70000)*degree
        Base=env["Scalar"]
        class Counted(Base):
            def charge(self,n):
                stat["scalar_mul_bound"]+=n
                stat["weighted_charge"]+=n*self.q.degree()
                assert stat["scalar_mul_bound"]<=420000
                assert stat["weighted_charge"]<=weighted
        self.base=Counted

    def ring(self,t):
        return self.base(self.C,t,self.stats)

    def split_degrees(self,t,f):
        rows=tuple(self.env["degrees"](t,f))
        self.env["part_product"](t,[a for a,_ in rows],self.o)
        self.stats["scalar_splits"]+=len(rows)-1
        assert self.stats["scalar_splits"]<=2048
        return rows

    def monics(self,t,f):
        for q,d in self.split_degrees(t,f):
            B=self.ring(q); a=B.reduct(f)
            assert len(a)-1==d
            if a:
                assert a[-1].gcd(q).is_one()
                a=B.pscale(a,B.inv(a[-1])) if not a[-1].is_one() else a
                assert a[-1].is_one()
            yield q,a

    def gcd(self,t,f,g):
        output=[]
        todo=[(t,f,g)]
        while todo:
            q,a,b=todo.pop()
            self.stats["euclidean_states"]+=1
            assert self.stats["euclidean_states"]<=8192
            for child,bb in self.monics(q,b):
                D=self.ring(child)
                aa=D.reduct(a)
                if not bb:
                    output.extend(self.monics(child,aa))
                else:
                    rest=D.pd(aa,bb)[1]
                    assert len(rest)<len(bb)
                    todo.append((child,bb,rest))
        self.env["part_product"](t,[q for q,_ in output],self.o)
        return tuple(output)

    def common(self,q,f,others):
        parts=[(q,f)]
        for g in others:
            refined=[]
            for t,p in parts:
                if len(p)<=1:
                    refined.append((t,p))
                else:
                    refined.extend(self.gcd(t,p,g))
            parts=refined
        self.env["part_product"](q,[t for t,_ in parts],self.o)
        return tuple(parts)

    def hex(self,f):
        return bytes(int(x)%P for x in f.coeffs()).hex()

class RAlg:
    """Native monic r quotient over a scalar T component; no r-field assumption."""
    def __init__(self,N,t,q):
        self.N,self.t=N,t
        self.B=N.ring(t)
        self.q=self.B.reduct(q)
        assert len(self.q)>=2 and self.q[-1].is_one()
        self.o=(N.o,)
        self.z=()

    def red(self,a):
        a=self.B.reduct(a)
        return self.B.pd(a,self.q)[1] if len(a)>=len(self.q) else a

    def add(self,a,b):
        z=self.N.z
        return self.N.trim((a[i] if i<len(a) else z)+(b[i] if i<len(b) else z)
                           for i in range(max(len(a),len(b))))

    def sc(self,a,k):
        return self.N.trim(c*k for c in a)

    def sub(self,a,b):
        return self.add(a,self.sc(b,-1))

    def mul(self,a,b):
        return self.red(self.B.pmul(a,b))

    def const(self,k):
        return self.sc(self.o,k)

def pack_digest(t,N):
    v=bytes.fromhex(N.hex(t))
    return N.hex(t) if t.degree()<=24 else "sha256:"+sha256(v).hexdigest()

def physical_polynomials(N,q,R,E,Delta):
    out=[]
    for t,rd in N.split_degrees(q,R):
        for c,ed in N.split_degrees(t,E):
            assert rd==18 and ed==6
            S=N.ring(c)
            p=S.exact(S.reduct(R),S.reduct(E))
            assert len(p)==13
            for h,p1 in N.monics(c,p):
                assert len(p1)==13
                # The accepted receipt pays disjointness on this exact off-T9 scope.
                B=N.ring(h)
                assert N.env["quadnorm"](B,p1,B.reduct(Delta)).gcd(h).is_one()
                deriv=N.trim(v*i for i,v in enumerate(p1[1:],1))
                for u,g in N.gcd(h,p1,deriv):
                    S1=N.ring(u)
                    rad=S1.exact(S1.reduct(p1),g)
                    assert rad and rad[-1].is_one()
                    out.append((u,rad))
    N.env["part_product"](q,[t for t,_ in out],N.o)
    return tuple(out)

def cross(E,v,w):
    a,b,c=v
    d,e,f=w
    return (E.sub(E.mul(b,f),E.mul(c,e)),E.sub(E.mul(c,d),E.mul(a,f)),
            E.sub(E.mul(a,e),E.mul(b,d)))

def row_parts(N,t,p,raw):
    E=RAlg(N,t,p)
    a,b,c,d,e,f=tuple(E.red(g) for g in raw)
    M=((a,b,c),(b,d,e),(c,e,f))
    crosses=tuple(cross(E,M[i],M[j]) for i,j in combinations(range(3),2))
    total_rank2,only_zero_first,low=0,0,0
    tasks=[]
    pending=[(t,p)]
    # It follows from exact phase-1 determinant plus R=EQ that det is zero.
    val=()
    for x,y in zip(M[2],crosses[0],strict=True):
        val=E.add(val,E.mul(x,y))
    assert not val
    for W in crosses:
        rest=[]
        for q,pp in pending:
            for q1,bad in N.gcd(q,pp,W[0]):
                B=N.ring(q1)
                w=tuple(B.reduct(z) for z in W)
                good=B.exact(B.reduct(pp),bad)
                if len(good)>1:
                    total_rank2+=q1.degree()*(len(good)-1)
                    # w0 is a unit on this squarefree r cofactor.
                    tasks.append((q1,good,w))
                if len(bad)>1:
                    rest.append((q1,bad))
        pending=rest
    for q,pp in pending:
        for q1,g in N.common(q,pp,[v for W in crosses for v in W]):
            B=N.ring(q1)
            zz=B.exact(B.reduct(pp),g)
            only_zero_first+=q1.degree()*(len(zz)-1)
            low+=q1.degree()*(len(g)-1)
            if len(g)>1:
                print("OPEN rank-at-most-one",q1.degree(),len(g)-1,
                      "scale",pack_digest(q1,N),flush=True)
    assert total_rank2+only_zero_first+low==t.degree()*(len(p)-1)
    return tasks,total_rank2,only_zero_first,low

def finite_forms(N,t,p,W,Delta,U,V,reverse):
    L=RAlg(N,t,p)
    m,a,s,L0=L.mul,L.add,L.sc,L.sub
    w0,w1,w2=tuple(L.red(x) for x in W)
    delta=L.red(Delta)
    # Homogeneous gauge avoids both scalar-ring and physical w0/Delta inversions.
    sigma=m(w0,delta); tau=m(w1,delta)
    M=tuple(a(m(w1,L.red(u)),m(w0,L.red(v))) for u,v in zip(U,V,strict=True))
    pN,jN,kN=M[2],M[1],a(M[0],s(sigma,D[1]))
    an=L0(tau,s(sigma,D[4]))
    CN=L0(a(s(sigma,D[3]),s(an,D[4])),pN)
    an2,sigma2=m(an,an),m(sigma,sigma)
    A=a(an2,m(sigma,CN))
    B=a(L0(m(pN,an),m(sigma,jN)),s(sigma2,D[2]))
    if not reverse:
        G=a(L0(m(jN,an),m(sigma,kN)),s(sigma2,D[1]))
        Psi=L0(m(sigma,a(a(s(pN,D[3]),s(jN,D[4])),L0(M[0],s(tau,D[2])))),m(pN,pN))
        Chi=L0(L0(L0(m(jN,CN),s(sigma2,D[0])),s(m(an,sigma),D[1])),s(G,D[4]))
        F2=a(m(B,B),m(A,Psi))
        F1=a(m(G,B),m(A,Chi))
        para=L0(m(w0,w2),m(w1,w1))
        return para,F2,F1
    SN=L0(B,s(A,D[4]))
    PN=a(a(m(an,L0(s(sigma,D[2]),jN)),s(an2,D[3])),
         m(L0(s(sigma,D[3]),pN),CN))
    JN=L0(s(A,2),SN)
    KN=a(L0(A,SN),PN)
    AK=m(A,KN); J2=m(JN,JN)
    QN=L0(J2,s(AK,4))
    Kap=L0(m(kN,PN),s(L0(m(an,A),m(sigma,SN)),D[0]))
    d=L0(tau,s(sigma,22))
    AN=a(m(m(d,QN),L0(s(J2,6),s(AK,4))),
         m(m(m(sigma,JN),KN),L0(s(J2,6),s(AK,22))))
    BN=s(a(m(m(sigma,KN),L0(J2,s(AK,3))),m(m(d,JN),QN)),-5)
    RN=a(a(m(AN,AN),m(JN,m(AN,BN))),m(AK,m(BN,BN)))
    guard=m(m(m(sigma,A),m(Kap,KN)),QN)
    return RN,guard,AN,BN,(kN,jN,pN,tau,sigma),(PN,s(SN,-1),A),(L0(m(an,A),m(sigma,SN)),m(sigma,A)),Kap

def apply_finite(N,t,p,W,Delta,U,V,reverse):
    para,F2,F1=finite_forms(N,t,p,W,Delta,U,V,False)
    common=N.common(t,p,(para,F2,F1))
    true_count=sum(q.degree()*(len(s)-1) for q,s in common)
    if not reverse:
        return true_count,None
    outcomes=0
    for q,h in common:
        if len(h)==1:
            continue
        RN,guard,AN,BN,Ln,qn,dn,Kap=finite_forms(N,q,h,W,Delta,U,V,True)
        for t1,g in N.gcd(q,h,guard):
            T=N.ring(t1)
            paid=T.exact(T.reduct(h),g)
            if len(paid)==1:
                continue
            A=RAlg(N,t1,paid)
            # Check the full original inverse polynomial after the true guards.
            check=[() for _ in range(7)]
            for i,x in enumerate(Ln):
                for j,y in enumerate(qn):
                    check[i+j]=A.add(check[i+j],A.mul(A.red(x),A.red(y)))
            for i,c in enumerate(D):
                check[i]=A.sub(check[i],A.sc(A.red(dn[0]),c))
                check[i+1]=A.sub(check[i+1],A.sc(A.red(dn[1]),c))
            assert check[0]==A.red(Kap) and all(not v for v in check[1:])
            for t2,left in N.gcd(t1,paid,RN):
                if len(left)==1:
                    continue
                for t3,bad in N.gcd(t2,left,BN):
                    S=N.ring(t3)
                    good=S.exact(S.reduct(left),bad)
                    if len(bad)>1:
                        assert not S.pd(S.reduct(AN),bad)[1]
                        print("OPEN simultaneous reverse coefficient support",t3.degree(),len(bad)-1,
                              "scale",pack_digest(t3,N),flush=True)
                    if len(good)>1:
                        print("OPEN nonempty ordered reverse norm (no tableau lift)",t3.degree(),len(good)-1,
                              "scale",pack_digest(t3,N),flush=True)
                    outcomes+=t3.degree()*(len(bad)+len(good)-2)
    assert 0<=outcomes<=true_count
    return true_count,outcomes

def main():
    assert __debug__ and 3<=len(sys.argv)<=4 and sys.argv[1] in ("tri2","tri1640-rank","tri1640-reverse")
    mode=sys.argv[1]
    small=mode=="tri2"
    reverse=mode!="tri1640-rank"
    cap(resource.RLIMIT_AS,1024**3)
    cap(resource.RLIMIT_CPU,105 if not reverse else 165)
    cap(resource.RLIMIT_FSIZE,64*1024)
    signal.signal(signal.SIGALRM,timeout)
    signal.setitimer(signal.ITIMER_REAL,115 if not reverse else (25 if small else 180))
    root=Path(sys.argv[3]) if len(sys.argv)==4 else Path(__file__).resolve().parent.parent
    for slug,digest in PINS:
        folder=root/slug
        for ln in checked(folder/"SHA256SUMS",digest).decode("ascii").splitlines():
            h,n=ln.split("  ",1)
            assert Path(n).name==n
            checked(folder/n,h)
    data={k:checked(root/n,h).decode("utf-8" if k=="result_proof" else "ascii") for k,(n,h) in FILES.items()}
    tri,quo=(data[k].splitlines() for k in ("tri","quo"))
    assert tri[-1]=="READY guarded triangular preprocessing only "+LEDGER
    rec=[s for s in tri if s.startswith(("BASE ","TRIPLES ","TRI "))]
    assert len(rec)==7 and sha256("".join(s+"\n" for s in rec).encode("ascii")).hexdigest()==LEDGER
    assert data["tri2full"].splitlines()[-1]=="EMPTY fixed paid TRI2 Delta-unit support by original inverse and reverse"
    assert CAPS["tri2"][0] in data["compact_small"].splitlines()[0]
    assert CAPS["tri1641"][0] in data["compact_large"].splitlines()[0]
    tag,x=rec[1].split()
    tr=bytes.fromhex(x)
    assert tag=="TRIPLES" and len(tr)==324 and all(v<P for v in tr)
    (C,z,o,T,Delta,U,V,W,wire,exact),env=library(data,tr,quo)
    if small:
        assert rec[3].split()[:4]==["TRI","5","2","12150c121401"]
        q=C([18,21,12,18,20,1])
        stream="tri2"
    else:
        assert rec[2].split()[:3]==["TRI","1642","1"]
        u=bytes.fromhex(rec[2].split()[3])
        assert len(u)==1643 and sha256(u).hexdigest()==BIG_PRE
        q1=env["exact_scalar"](C(list(u)),T-5)
        assert q1.degree()==1641 and sha256(bytes.fromhex(wire(q1))).hexdigest()==BIG
        q=env["exact_scalar"](q1,T-9)
        assert q.degree()==1640 and (q%(T-9)).is_zero() is False
        stream="tri1641"
        print("OPEN separate T=9; not tested by this off-T9 scope",flush=True)
    assert q.is_monic() and q.gcd(q.derivative())==o
    *raw,R,E=load_capsule(Path(sys.argv[2]),stream,C)
    N=Native(C,env,"reverse" if reverse else "rank",q.degree())
    # Literal guarded Q reconstruction and exact disjointness before any finite step.
    B=N.ring(q)
    assert Delta[2].gcd(q)==o
    assert all(env["quadnorm"](B,B.reduct(U[i]),B.reduct(Delta)).gcd(q)==o for i in (0,2))
    roots=physical_polynomials(N,q,R,E,Delta)
    print("phase2",mode,"scale count",q.degree(),"radical components",len(roots),flush=True)
    cap_count=sum(t.degree()*(len(p)-1) for t,p in roots)
    nr,ni,nl,nt,nk=0,0,0,0,0
    for t,p in roots:
        if len(p)==1:
            continue
        tasks,rk,ni0,nl0=row_parts(N,t,p,raw)
        nr+=rk; ni+=ni0; nl+=nl0
        for u,pp,W1 in tasks:
            nt0,nk0=apply_finite(N,u,pp,W1,Delta,U,V,reverse)
            nt+=nt0
            if nk0 is not None:
                nk+=nk0
    assert nr+ni+nl==cap_count and nt<=nr
    print("native geometric radical / finite rank-two / zero-first / low-rank / true inverse candidates",
          cap_count,nr,ni,nl,nt,flush=True)
    print("native deterministic counters",N.stats,flush=True)
    if not reverse:
        print("OPEN original ordered reverse not run; low rank preserved separately",flush=True)
    else:
        print("native finite rank-two ordered-reverse necessary survivors",nk,flush=True)
        if nl or nk:
            print("OPEN native rank/final support; no tableau lift",flush=True)
        else:
            print("EMPTY native fixed scope off every separately held scale",flush=True)
        if small:
            assert nl==nk==0 and nt==60
            print("TRI2 end-to-end same-path 60 original inverse candidates and reverse EMPTY match",flush=True)

if __name__ == "__main__":
    main()
    sys.stdout.flush()
    sys.stderr.flush()
    os._exit(0)
