"""Held distinct-clock injectivity test, original primitive and fixed prime only."""
from hashlib import sha256
from json import dumps, loads
from pathlib import Path
from resource import RLIMIT_AS, RLIMIT_CPU, setrlimit
import sys

BASE = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-"
REPEAT = BASE+"off-marker-compatible-old-square-rank-one-stage-twelve-repeat-only-selector"
REPEAT_SRC = "98a76279c1349e3c36a273ef9c53b09b88088d83ab3ab4aad2e5b35f16607802"
REPEAT_MANIFEST = "d83e148c69326ef73be0584748fe9a04b628abbd6495beeabc464c3a58d8e746"
REPEAT_RESULT = "e0c31741ea876504d5d2c16ce2f38fb2883184fb2165e35610ba1193568abf42"
REPEAT_RECEIPT = "c5e8fd615c8236f180ad8363e782468247743088f5dfefee91435dfd646dee37"
CUT = b'\n    cub=(cs*k0-c0*ks).exact(Pi,"same-clock cubic exact old-label division")\n'
CUT_LEN = 5676
CUT_SHA = "a6d4706c48b22721f2804742c519ffe9bd997a2722c20785c3728588065bf604"
RET = b'\n    return L,U,p,(H*cs+I*ks).exact(Pi,"actual distinct primitive quotient"),ps.deg(),S.deg()\n'


def fixed(path, digest):
    with path.open("rb") as f:
        s=f.read(32769)
    if len(s)>32768 or sha256(s).hexdigest()!=digest:
        raise ValueError("wrong bounded pinned source: "+str(path))
    return s


def prior(root):
    old=root/REPEAT
    fixed(old/"SHA256SUMS",REPEAT_MANIFEST)
    fixed(old/"RESULT.sha256",REPEAT_RESULT)
    rec=loads(fixed(old/"receipt.txt",REPEAT_RECEIPT))
    n=rec["determinant"]
    if (rec["status"]!="EMPTY true eleventh-twelfth repeat in stated chart"
        or [rec[k] for k in ("prime","U_degree","F_repeat_degree",
                              "primitive_input_degree","primitive_degree")]!=[65537,4,3,5,6]
        or len(n)!=2 or not any(any(i) for i in n)
        or any(rec[k] for k in ("r_gcds","signed_chains","stage_rows_solved","distinct_test"))):
        raise ValueError("wrong observed repeat-only receipt")
    raw=fixed(old/"replay.py",REPEAT_SRC)
    if raw.count(CUT)!=1:
        raise ValueError("wrong repeat-free coefficient boundary")
    raw=raw.split(CUT,1)[0]
    if len(raw)!=CUT_LEN or sha256(raw).hexdigest()!=CUT_SHA:
        raise ValueError("wrong canonical true primitive source cut")
    ns={"__name__":"_fixed_repeat_free_primitive","__file__":str(old/"replay.py")}
    exec(compile(raw+RET,"<same actual S before repeat cubic/determinant>","exec"),ns)
    return ns,rec


def pencil_det(P,L,U,p,R):
    # P now represents polynomials in a fresh output parameter z.
    # Six rows of X-coefficients of U,XU,zp-R,X(zp-R),... .
    dp={0:P(L,[1])}
    zp=0
    max_z=0
    for j in range(6):
        if j<2:
            row=[P(L,[U[i-j]]) for i in range(6)]
        else:
            row=[P(L,[L.neg(R[i-j+2]),p[i-j+2]]) for i in range(6)]
        nxt={}
        if j>=2:
            max_z+=1
        for mask,v in dp.items():
            for i,a in enumerate(row):
                if ((mask>>i)&1) or not a or not v:
                    continue
                zp+=(v.deg()+1)*(a.deg()+1)
                z=v*a
                if (mask>>(i+1)).bit_count()&1:
                    z=-z
                dst=mask|(1<<i)
                w=nxt.get(dst,P(L))+z
                if w.deg()>max_z:
                    raise ValueError("a padded pencil term exceeded its true parameter grade")
                nxt[dst]=w
        dp=nxt
    if zp>624:
        raise ValueError("fixed six-row symbolic coefficient product cap")
    return dp.get(63,P(L)),zp


def neg_cubic_norm(P,L,C):
    # c0,..,c4=e,d,c,b,a in the quartic, no inverse of its leading a.
    e,d,c,b,a=(C[i] for i in range(5))
    add,neg,m=L.add,L.neg,L.mul
    def k(j):
        return L.cast(j)
    s2=add(m(b,d),neg(m(k(4),a,e)))
    s3=add(add(m(b,b,e),m(a,d,d)),neg(m(k(4),a,c,e)))
    G=P(L,[neg(s3),s2,neg(c),L.one])
    Gp=P(L,[s2,m(k(-2),c),k(3)])
    x=P(L,[0,1])
    z0,z1,z2=(u.rem(G) for u in (Gp,x*Gp,x*x*Gp))
    def minor(u,v,i,j):
        return add(m(u[i],v[j]),neg(m(u[j],v[i])))
    # Columns are G', w G', w^2 G' on 1,w,w^2. Hence -Norm(G') is Disc(G).
    norm=add(add(m(z0[0],minor(z1,z2,1,2)),neg(m(z0[1],minor(z1,z2,0,2)))),
             m(z0[2],minor(z1,z2,0,1)))
    return neg(norm)


def main():
    if not __debug__ or len(sys.argv)!=1:
        raise ValueError("fixed held distinct-only witness")
    setrlimit(RLIMIT_CPU,(20,25))
    setrlimit(RLIMIT_AS,(384*2**20,384*2**20))
    import flint as fl
    if fl.__version__!="0.9.0":
        raise ValueError("wrong pinned modular backend")
    root=Path(__file__).resolve().parent.parent
    ns,rep=prior(root)
    env,old,rank=ns["coefficient_env"](root)
    need=env["need"]
    try:
        h,p48,word=env["inputs"](old,root)
        K=env["Base"](fl,p48)
        num,den=env["decode_r"](word)
        p0=env["P0"]
        need(p0==65537 and den%p0,"same authenticated receiver denominator unit")
        r=K.mul(K.ctx([a%p0 for a in num]),K.c(pow(den,-1,p0)))
        d=h["old_guards"](K,r,{"exact_guard_groups":[]})
        need(d is not None,"same original old scalar ingress")
        data=env["original_data"](K,r,d)
        L,U,p,R,ds,dS=ns["repeat_cubic"](env,K,data)
        need(ds==rep["primitive_input_degree"] and dS==rep["primitive_degree"]
             and U.deg()==4 and p.deg()==2 and R.deg()<=2,
             "same true calibrated primitive and exact quotient caps")
        P=env["Poly"]
        C,n=pencil_det(P,L,U,p,R)
        need(C.deg()==4 and L.wire(C[4])==rank["determinant"],
             "leading coefficient must be the exact observed padded rank determinant")
        D=neg_cubic_norm(P,L,C)
        ans=dict(status=("EMPTY genuinely distinct eleventh-twelfth clocks in stated chart"
                         if D!=L.zero else "OPEN distinct-clock discriminant zero"),
                 prime=p0,U_degree=U.deg(),R_degree=R.deg(),p_degree=p.deg(),
                 pencil_degree=C.deg(),pencil_products=n,leading_matches_saved_rank=True,
                 pencil=[L.wire(C[j]) for j in range(5)],discriminant=L.wire(D),
                 base_products=K.products,base_unit_inverses=len(K.cache),
                 repeated_test=False,stage_rows_solved=0,r_gcds=0,signed_chains=0)
    except env["Open"] as e:
        ans=dict(status="OPEN guarded distinct reduction",prime=65537,reason=str(e),
                 repeated_test=False,stage_rows_solved=0,r_gcds=0,signed_chains=0)
    wire=dumps(ans,sort_keys=True,separators=(",",":"))
    if len(wire.encode("utf-8"))>8191:
        raise ValueError("fixed stdout cap")
    print(wire,flush=True)


if __name__=="__main__":
    main()
