"""Held original same-clock twelfth determinant, one authenticated place."""
from hashlib import sha256
from json import dumps, loads
from pathlib import Path
from resource import RLIMIT_AS, RLIMIT_CPU, setrlimit
import sys

BASE = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-"
OLD = BASE+"off-marker-compatible-old-square-rank-one-stage-eleven-compressed-psi-selector"
PROOF = BASE+"off-marker-compatible-old-square-rank-one-stage-twelve-hermite-primitive"
SCRIPT = "5e2792896bd35437b3f0a22d601de24cbb268992e20ec25d8be7066c1bb18343"
OLD_MANIFEST = "2bccead15822cecdb1f1ec6a59b6a098ab6dd25a60d91a7aea971d8c75626096"
OLD_RESULT = "f210b55d79fa9a3ba679249aab4330d4068d0824985c5110269e46e07b495197"
OLD_RECEIPT = "df0b27e2403bdda0d9a73eda1975f455ee6e6ec44fc948be953a5e58c77daaae"
PROOF_MANIFEST = "cb46c69e136f3f2e2091b97623b1bc2ccbeb4e9ce7d5be9ba33625453fbf611c"
PROOF_README = "405f07fec9ff05a1bbbbc8fd4c514c31810159f6d9c45630c0c551bc055ef939"
CUT = b"\n\ndef det6(L,U,F):\n"
CUT_LEN = 16963
CUT_SHA = "25846ba6692520af64bbfc4fd4d3cb220a388fc60e39a155dcb5ae511d7382e0"
RET = b"    return L,U,pp,j2\n"


def fixed(path, digest):
    with path.open("rb") as f:
        s=f.read(32769)
    if len(s)>32768 or sha256(s).hexdigest()!=digest:
        raise ValueError("wrong bounded immutable input: "+str(path))
    return s


def coefficient_env(root):
    old=root/OLD
    fixed(root/PROOF/"SHA256SUMS",PROOF_MANIFEST)
    fixed(root/PROOF/"README.md",PROOF_README)
    fixed(old/"SHA256SUMS",OLD_MANIFEST)
    fixed(old/"RESULT.sha256",OLD_RESULT)
    rec=loads(fixed(old/"receipt.txt",OLD_RECEIPT))
    d=rec["determinant"]
    if (rec["status"]!="PAID actual first-nine grade-seven rank in stated chart"
        or [rec[n] for n in ("prime","base_degree","quadratic_degree","selected_old_square_column",
                             "U_degree","p_Psi_degree")]!=[65537,48,2,1,4,2]
        or len(d)!=2 or not any(any(a) for a in d) or any(len(a)>48 for a in d)
        or any(rec[k] for k in ("signed_chains","old_receiver_gcds","head_rows_solved",
                                "zero_clock_removed","dirty_clock_removed"))):
        raise ValueError("wrong rank receipt or marked scope")
    s=fixed(old/"replay.py",SCRIPT)
    if s.count(CUT)!=1:
        raise ValueError("wrong determinant exclusion boundary")
    s=s.split(CUT,1)[0]
    if len(s)!=CUT_LEN or sha256(s).hexdigest()!=CUT_SHA or s.count(RET)!=1 or not s.endswith(RET):
        raise ValueError("wrong canonical coefficient boundary or return adapter")
    # Only export locals of the verified coefficient function; do not import
    # or call its determinant, main, or any unrelated numerical path.
    s=s[:-len(RET)]+b"    return locals()\n"
    env={"__name__":"_fixed_original_coefficients_only","__file__":str(old/"replay.py")}
    exec(compile(s,"<pinned first-nine coefficients, without determinant>","exec"),env)
    return env,old,rec


def repeat_cubic(env,K,d):
    need,P=env["need"],env["Poly"]
    L,U,p=d["L"],d["U"],d["pp"]
    x,dx,Y=d["XL"],d["XL"]-2,d["Y"]
    I,H,E=d["I"],d["HL"],d["E"]
    Bo,T,Pi=d["bL"],d["tL"],d["bL"]*d["tL"]*d["Yfactor"]
    P0=d["P"][0]; P5=d["P"][5]
    Pl,ml=d["P"].lift(L),d["mark_m"].lift(L)
    lift=L.cast
    need(U.deg()==4 and p.deg()==2 and d["j2"]==1 and Pi.deg()==6,
         "same original normalized coefficient shape as the observed rank")
    # Verify endpoint normalizations without creating a new scalar inverse.
    t=d["t"]
    t2=K.mul(t,t)
    t5=K.mul(t2,t2,t)
    need(K.mul(d["A"],P0)==K.c(4,3) and K.mul(d["A"],P5)==K.mul(-176,t5),
         "true fixed marker scalar and degree-five coefficient")
    a,b=dx*I,-(dx*H)
    scale=lift(K.mul(P0,P5))
    r=P(L,[L.mul(lift(P5),b[0]),L.mul(lift(P0),b[6])])
    ps=b.scale(scale)-Pl*r
    qs=a.scale(scale)+ml*r
    need(ps[0]==L.zero and ps.deg()<=5 and qs.deg()<=3 and r.deg()<=1
         and ps+Pl*r==b.scale(scale) and qs-ml*r==a.scale(scale),
         "true invisible input: scalar primitive and original pure degrees")
    S=P(L,[L.zero]+[L.mul(ps[j],lift(K.c(1,j+1))) for j in range(6)])
    need(S[0]==L.zero and P(L,[L.mul(S[j+1],lift(K.c(j+1))) for j in range(6)])==ps,
         "integral of the genuine scalar input, not a free polynomial")
    ls=(S-Pl.scale(L.mul(S.eval(lift(K.c(2))),lift(K.c(-3,4))))).exact(dx,"filled S quotient")
    fi=d["fI"].lift(L)
    al=(-(ls*fi)).rem(Bo)
    need(not (ls+d["fL"]*al).rem(Bo),"actual harmonic scalar fit")
    den=Bo*x*x*dx
    ti=d["ti"].lift(L)
    need((ti*den).rem(T)==P(L,[1]),"true late-fit denominator unit multiply-back")
    k=K.mul(6*d["q"],K.inv(d["Phi"]))
    rhs=(d["Zs"].lift(L)*ls+d["GZ"].lift(L)*al).rem(T).scale(lift(-k))
    mu=(rhs*ti).rem(T)
    need((mu*den).rem(T)==rhs,"actual late S fit multiply-back")
    # No solve of a stage or affine system; the same short fit as for Psi.
    C=d["C"]
    f3=(I*(ls+d["fL"]*al).exact(Bo,"actual S harmonic division")+E*al-C*mu
        ).exact(T,"actual S late division")
    omega=d["omega"]
    eta=f3.eval(Y)
    ap=d["Aper"].scale(k).lift(L)
    dm=d["Dm"].lift(L)

    def pair(l,a,m,e):
        v=ap.scale(e)-m.scale(omega)
        c=a.scale(omega)-Bo.scale(e)+v*dm
        k=l.scale(omega)+v*Pl
        need(c.deg()<=3 and k.deg()<=6,"old-output coefficient degree caps")
        return c,k

    c0,k0=pair(d["Lpsi"].lift(L),d["Apsi"].lift(L),d["mu"].lift(L),d["eta"])
    cs,ks=pair(ls,al,mu,eta)
    need(H*c0+I*k0==Pi*p,"same genuine pure kernel and scaling")
    need(H*cs+I*ks==Bo*T*(f3.scale(omega)-d["O3"].scale(eta)),
         "same actual compensated S output and affine scale")
    cub=(cs*k0-c0*ks).exact(Pi,"same-clock cubic exact old-label division")
    need(cub.deg()<=3,"true cubic degree cap")
    return L,U,cub,ps.deg(),S.deg()


def det_repeat(L,U,F):
    # Ascending columns, rows U,XU,X^2U,F,XF,X^2F,X^3F. No inversions.
    dp={0:L.one}
    seen=0
    for p,n in ((U,3),(F,4)):
        for j in range(n):
            row=[p[i-j] for i in range(7)]
            nxt={}
            for mask,v in dp.items():
                for i,a in enumerate(row):
                    if ((mask>>i)&1) or a==L.zero or v==L.zero:
                        continue
                    seen+=1
                    z=L.mul(v,a)
                    if (mask>>(i+1)).bit_count()&1:
                        z=L.neg(z)
                    dst=mask|(1<<i)
                    nxt[dst]=L.add(nxt.get(dst,L.zero),z)
            dp=nxt
    if seen>448:
        raise ValueError("fixed subset determinant cap")
    return dp.get(127,L.zero),seen


def main():
    if not __debug__ or len(sys.argv)!=1:
        raise ValueError("fixed held same-clock determinant")
    setrlimit(RLIMIT_CPU,(20,25))
    setrlimit(RLIMIT_AS,(384*2**20,384*2**20))
    import flint as fl
    if fl.__version__!="0.9.0":
        raise ValueError("wrong exact modular backend")
    root=Path(__file__).resolve().parent.parent
    env,old,rec=coefficient_env(root)
    need=env["need"]
    try:
        h,p48,word=env["inputs"](old,root)
        K=env["Base"](fl,p48)
        num,den=env["decode_r"](word)
        p0=env["P0"]
        need(p0==65537 and den%p0,"same receiver denominator unit at fixed prime")
        r=K.mul(K.ctx([a%p0 for a in num]),K.c(pow(den,-1,p0)))
        d=h["old_guards"](K,r,{"exact_guard_groups":[]})
        need(d is not None,"original old scalar ingress at the authenticated prime")
        coeff=env["original_data"](K,r,d)
        L,U,F,ds,dS=repeat_cubic(env,K,coeff)
        w,ops=det_repeat(L,U,F)
        ans=dict(status=("EMPTY true eleventh-twelfth repeat in stated chart"
                         if w!=L.zero else "OPEN padded repeat determinant zero"),
                 prime=p0,U_degree=U.deg(),F_repeat_degree=F.deg(),primitive_input_degree=ds,
                 primitive_degree=dS,determinant=L.wire(w),subset_products=ops,
                 base_products=K.products,base_unit_inverses=len(K.cache),
                 distinct_test=False,stage_rows_solved=0,r_gcds=0,signed_chains=0)
    except env["Open"] as er:
        ans=dict(status="OPEN guarded repeat reduction",prime=65537,reason=str(er),
                 stage_rows_solved=0,r_gcds=0,signed_chains=0,distinct_test=False)
    wire=dumps(ans,sort_keys=True,separators=(",",":"))
    if len(wire.encode("utf-8"))>8191:
        raise ValueError("fixed stdout cap")
    print(wire,flush=True)


if __name__=="__main__":
    main()
