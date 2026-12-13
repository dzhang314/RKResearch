"""Held two-field exact old-clock and same-embedding real sign gate."""
from hashlib import sha256
from json import dumps, loads
from math import gcd
from pathlib import Path
from resource import RLIMIT_AS, RLIMIT_CPU, setrlimit
import sys

BASE = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-"
PROJ = BASE + "off-marker-compatible-old-square-rank-one-cleared-scale-selector"
SRC_SHA = "d08648b988bb47f7c61087faa3ae649675a02fdfb0e8447947dfbf76d8679f86"
CUT_SHA = "1332fe28bee8fcc28defb927a9e100a1c2e06e5c62f3cc08052288e44e4fcd43"
REC_SHA = "b5a84c8f1c042f3d0c2de03488b7144c36ade51bda6352e169bb3d9b228618be"
DEGREES = (9,48)
FIELD_BITS = 131072
STURM_BITS = 262144


class Open(Exception):
    pass


def need(ok, why):
    if not ok:
        raise Open(why)


def file(path, digest):
    with path.open("rb") as f:
        s = f.read(16385)
    if len(s)>16384 or sha256(s).hexdigest()!=digest:
        raise ValueError("wrong fixed source or receipt")
    return s


def prefix(path):
    src = file(path,SRC_SHA)
    mark = b"\ndef sylvester_at(fl, F, G, t):\n"
    if src.count(mark)!=1:
        raise ValueError("wrong coefficient-only source boundary")
    pre = src.split(mark,1)[0]
    if len(pre)!=5251 or sha256(pre).hexdigest()!=CUT_SHA:
        raise ValueError("wrong fixed coefficient prefix")
    env = {"__name__":"_old_rank_coefficients_only","__file__":str(path)}
    exec(compile(pre,"<fixed proof coefficients only>","exec"),env)
    return env


def fields(src):
    lines = src.decode("utf-8").splitlines()
    rec = list(map(loads,lines))
    if (len(rec)!=8 or rec[0]["resultant_t_degree"]!=134
        or rec[-1]["live_scale_degree_radical"]!=74):
        raise ValueError("wrong exact projection coverage")
    out = [a for a in rec[1:-1] if a.get("status")=="OPEN necessary scale"
           and a["degree"] in DEGREES]
    if [a["degree"] for a in out]!=list(DEGREES):
        raise ValueError("wrong two authorized factors")
    for a in out:
        if (a["exponent"]!=1 or a["specialized_r_degrees"]!=[5,6]
            or a["exact_t_guards"] or len(a["factor"])!=a["degree"]+1
            or not all(type(c) is int and c.bit_length()<=256 for c in a["factor"])):
            raise ValueError("wrong factor records")
    return out


def bits(p, cap):
    a = [int(c) for c in p.numer().coeffs()]
    d = int(p.denom())
    need(d>0 and max([d.bit_length()]+[c.bit_length() for c in a])<=cap,
         "exact coefficient height cap")
    return a,d


def wire(p):
    a,d = bits(p,FIELD_BITS)
    h = sha256()
    for i in [len(a),d]+a:
        x = abs(i).to_bytes(max(1,(i.bit_length()+7)//8),"big")
        h.update(bytes([i<0])+len(x).to_bytes(4,"big")+x)
    return h.hexdigest()


class Field:
    def __init__(self,fl,f):
        self.Q,self.c = fl.fmpq_poly,fl.fmpq
        self.f = self.Q(f)
        self.zero,self.one,self.t = (self.Q(a) for a in ([],[1],[0,1]))
        need(self.f.degree() in DEGREES and self.f.gcd(self.f.derivative()).degree()==0,
             "wrong canonical separable field degree")

    def red(self,p):
        v = p%self.f
        need(v.degree()<self.f.degree(),"exact field representative degree")
        bits(v,FIELD_BITS)
        return v

    def mul(self,*values):
        u = self.one
        for a in values:
            u = self.red(u*a)
        return u

    def scale(self,p,a,b=1):
        return p*self.c(a,b)

    def inv(self,p):
        need(bool(p),"zero coefficient in field inverse")
        d,a,b = p.xgcd(self.f)
        need(d.degree()==0 and a*p+b*self.f==d,"unpaid field Bézout inverse")
        out = self.red(a/d[0])
        need(self.mul(out,p)==self.one,"field inverse multiply-back")
        return out


def trim(a):
    a = list(a)
    while a and not a[-1]:
        a.pop()
    return a


def div_r(a,b,K):
    need(b and b[-1]==K.one,"division by a nonmonic receiver factor")
    z = list(a)
    q = [K.zero]*max(0,len(z)-len(b)+1)
    while len(z)>=len(b):
        j = len(z)-len(b)
        q[j] = z[-1]
        for i,c in enumerate(b):
            z[i+j] = z[i+j]-K.mul(q[j],c)
        need(not z[-1],"receiver coefficient cancellation")
        z = trim(z)
    q = trim(q)
    check = [K.zero]*max(len(a),len(z),max(0,len(q)+len(b)-1) if q else 0)
    for i,u in enumerate(q):
        for j,v in enumerate(b):
            check[i+j] = check[i+j]+K.mul(u,v)
    for i,c in enumerate(z):
        check[i] = check[i]+c
    need(trim(check)==a and len(z)<len(b),"exact receiver quotient/remainder")
    return q,z


def head(F,G,K):
    F,G = (trim(K.red(K.Q(c)) for c in L) for L in (F,G))
    need([len(F),len(G)]==[6,7],"unexpected specialized original receiver degrees")

    def monic(poly):
        iv = K.inv(poly[-1]) if poly[-1]!=K.one else K.one
        return [K.mul(a,iv) for a in poly]

    a,b = monic(G),monic(F)
    degrees = [len(a)-1,len(b)-1]
    for _ in range(6):
        if not b:
            break
        _,v = div_r(a,b,K)
        if v:
            degrees.append(len(v)-1)
        a,b = b,monic(v) if v else []
    need(not b and len(a)==2 and a[-1]==K.one,
         "expected exactly one original affine receiver gcd")
    need(not div_r(F,a,K)[1] and not div_r(G,a,K)[1],"common receiver multiply-back")
    return -a[0],degrees


def positive_primitive(p,Q):
    if not p:
        return p
    a,d = bits(p,STURM_BITS)
    c = gcd(*a)
    need(c>0,"positive signed-remainder content")
    out = Q([z//c for z in a])
    need(out*c==p*d,"positive-only signed-remainder normalization")
    return out


def tarski(K,v):
    Q = K.Q
    A = positive_primitive(K.f,Q)
    B = positive_primitive(K.red(K.f.derivative()*v),Q)
    need(B and B.degree()<A.degree(),"invalid Tarski index data")
    chain = [A,B]
    for _ in range(K.f.degree()):
        q,r = divmod(A,B)
        need(q*B+r==A and r.degree()<B.degree(),"exact signed division identity")
        if not r:
            break
        A,B = B,positive_primitive(-r,Q)
        chain.append(B)
    need(chain[-1].degree()==0 and len(chain)<=K.f.degree()+1,
         "unpaid zero-free signed remainder chain")

    def variations(minus):
        s = [((1 if u.leading_coefficient()>0 else -1) *
              (-1 if minus and u.degree()%2 else 1)) for u in chain]
        return sum(a!=b for a,b in zip(s,s[1:]))
    return variations(True)-variations(False),[p.degree() for p in chain]


def old_guards(K,r,out):
    one,t,powt = K.one,K.t,[K.one]
    m,sc = K.mul,K.scale
    for _ in range(5):
        powt.append(m(powt[-1],t))
    def tp(cs):
        return sum((c*a for c,a in zip(cs,powt)),K.zero)

    ds = (-1,20,-120,300,-330,132)
    A,B = tp([a*2**j for j,a in enumerate(ds)]),tp(ds)
    qt = tp((1,-24,180,-528,528))
    lt = tp((1,-36,360,-1320,1584))
    w = -80*m(t,qt)
    b1 = 3-40*t
    b2 = -2*tp((1,0,-240,1800,-5280,4752))
    b3 = -528*powt[5]
    z = 2-r
    rr = m(r,r)
    rz = m(r,z)
    fr = m(r,rz)
    h = 2+m(b1,r)+m(b2+2*b3,rr)
    jh,qh = -2*rz,m(w,rr)
    gh = h+qh-sc(jh,1,4)
    n0 = m(lt,z)-2*qt
    C = 2*n0
    D = 2*m(qt,2*h-gh)+m(z,n0)-m(qt,3*A+4*b3,fr)

    def guard(values):
        zero = [name for name,v in values if not v]
        out["exact_guard_groups"].append({"checked":list(name for name,v in values),"zero":zero})
        if zero:
            out["status"] = "EMPTY exact original guard"
            out["admissible_real_embeddings"] = 0
            return False
        return True

    need(all((t,A,B,qt)),"fixed live t guard has unexpected zero")
    if not guard((("r",r),("2-r",z),("h",h),("C",C),("D",D))):
        return
    ih = K.inv(h)
    j,q,g = m(jh,ih),m(qh,ih),m(gh,ih)
    e = sc(4+j-q,1,2)
    xi = sc(m(2*z+m(w,r),K.inv(z)),1,4)
    n = one-2*xi
    pi = m(rz,C,K.inv(D))
    s = m(D,K.inv(m(rz,C)))
    N = sc(m(n0,K.inv(qt)),1,2)
    Z = sc(gh-m(z,N),1,2)
    zeta = m(Z,ih)
    z0 = g-2*zeta
    beta = one-m(j,s)
    Phi = 2*zeta-3*e+sc(j,3,2)+4+m(j,s)
    M = q+2*g
    Sigma = 2+m(xi,pi)
    nr = m(zeta,zeta,pi)+m(zeta,z0,Sigma)+m(z0,z0)
    need(all((j,q,n,pi,s,z0)) and m(j,n)==q and m(pi,s)==one
         and 4-2*Sigma+pi==m(pi,n),"original automatic nonzero/clock identities")
    need(m(A,qt,r,4*m(h,K.inv(m(A,fr))),r,z0)==C
         and m(A,qt,fr,4*m(h-Z,K.inv(m(A,fr)))-3-4*m(b3,K.inv(A)))==D,
         "literal scaled old product multiply-back")
    if not guard((("beta",beta),("Phi",Phi),("M",M),("beta-g",beta-g),
                  ("Q(1)",1-e+j),("T(1)",1-Sigma+pi),("Norm_T(Z_s)",nr))):
        return
    Zold = sc(one,9,2)+sc(q,3,2)-e
    need(not (2*m(n,zeta-Zold)+m(M,xi-2*s))
         and not (m(beta-g,m(M,zeta)+m(m(M,xi)-2*m(n,Zold),z0))-
                  m(beta-zeta,n,q,z0)),"true two ratio multiply-backs")
    a = 4*h+jh-qh
    b = 8*D+m(r,C,2*z+m(w,r))
    nq = m(a,a)-16*m(h,jh)
    nt = m(b,b)-64*m(rz,C,D)
    need(nq==m(4*h*h,e*e-4*j) and nt==m(16*D*D,Sigma*Sigma-4*pi),
         "both exact discriminant scalings")
    if not guard((("harmonic discriminant numerator",nq),("late discriminant numerator",nt))):
        return
    tests = [K.one,nq,nt,m(nq,nt)]
    qry,chains = map(list,zip(*(tarski(K,x) for x in tests)))
    Nreal,SQ,ST,SQT = qry
    need(0<=Nreal<=K.f.degree() and all(abs(x)<=Nreal for x in qry[1:]),
         "impossible exact sign query ranges")
    table = {}
    for e1 in (1,-1):
        for e2 in (1,-1):
            a = Nreal+e1*SQ+e2*ST+e1*e2*SQT
            need(a>=0 and a%4==0,"impossible simultaneous sign counts")
            table[("+" if e1>0 else "-")+("+" if e2>0 else "-")] = a//4
    need(sum(table.values())==Nreal,"simultaneous sign partition")
    out.update(discriminant_wires=[wire(nq),wire(nt)],queries=qry,chains=chains,
               simultaneous_signs=table,admissible_real_embeddings=table["++"],
               status="OPEN necessary real embeddings" if table["++"] else "EMPTY simultaneous real guard")


def main():
    if not __debug__ or len(sys.argv)!=1:
        raise ValueError("fixed factors only; no disabled checks")
    setrlimit(RLIMIT_CPU,(45,50))
    setrlimit(RLIMIT_AS,(640*2**20,640*2**20))
    import flint as fl
    if fl.__version__!="0.9.0":
        raise ValueError("pinned exact arithmetic interface")
    root = Path(__file__).resolve().parent.parent / PROJ
    fs = fields(file(root/"receipt.txt",REC_SHA))
    env = prefix(root/"replay.py")
    (fbd,F),(gbd,G) = env["build"](fl,env["midpoint"]())
    if fbd!=(14,5) or gbd!=(18,6):
        raise ValueError("wrong checked true receiver coefficients")
    records = []
    for a in fs:
        o = {"degree":a["degree"],"exact_guard_groups":[]}
        try:
            ff = Field(fl,a["factor"])
            r,ds = head(F,G,ff)
            o.update(receiver_gcd_degree=1, receiver_euclid_degrees=ds, receiver_wire=wire(r))
            old_guards(ff,r,o)
        except Open as err:
            o.update(status="OPEN guard or computation",reason=str(err),
                     admissible_real_embeddings=None)
        records.append(o)
    live = sum(o["admissible_real_embeddings"] or 0 for o in records)
    partial = sum(o["admissible_real_embeddings"] is None for o in records)
    records.append({"known_live_real_embeddings":live,"unclassified_fields":partial,
                    "status":"OPEN necessary support" if live or partial else "EMPTY stated old rank-one branch"})
    for o in records:
        print(dumps(o,sort_keys=True,separators=(",",":")),flush=True)


if __name__=="__main__":
    main()
