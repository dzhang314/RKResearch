"""Held original physical same-clock twelfth test for the degree38 origin case."""
from ast import FunctionDef, parse
from hashlib import sha256
from json import dumps, loads
from pathlib import Path
from resource import RLIMIT_AS, RLIMIT_CPU, setrlimit
from signal import SIGALRM, alarm, signal
import sys

PIN_SHA = "80f3fa3e53bfb596aea742e1b7c13334e31959d65b52cec91a51daa81b3d4463"
SCRIPT_SHA = "39403379ac83d57f787c662e028734c8c3f1d00b45bbe29bc660e7273a527dee"
RECEIPT_SHA = "f8ee81ddb3537beb6640c45764b380e20cc31e7fe8899704e7f07cd3b85af30a"
HELPER_SHA = "98a76279c1349e3c36a273ef9c53b09b88088d83ab3ab4aad2e5b35f16607802"
CUT = b"\n\ndef timeout("
PREFIX_LEN = 12093
PREFIX_SHA = "79fe5123ca0d823965a0c7091910767ab6789685b6637b6a789ce790195d6fd4"
RET = b"    return U,pp,w,kd\n"
DET_LEN = 790
DET_SHA = "68b93e800462dcbc07eb5a53ee3fb7a8bf2d43b443eb8e9b148d57306bbfa378"


def need(ok,msg):
    if not ok:
        raise ValueError(msg)


def read(path,h):
    with path.open("rb") as f:
        b=f.read(131073)
    need(len(b)<=131072 and sha256(b).hexdigest()==h, "immutable source: "+path.name)
    return b


def inputs():
    here=Path(__file__).resolve().parent
    rows=[v.split("\t") for v in read(here/"PINNED.tsv",PIN_SHA).decode("utf-8").splitlines()]
    need(len(rows)==11 and len(set(map(tuple,rows)))==11,"eleven authenticated parent files")
    data={}
    script=None
    for h,s in rows:
        p=Path(s).parts
        need(len(p)==4 and p[:2]==("ai-generated","research")
             and all(v not in ("",".","..") for v in p),"immutable sibling source path")
        f=here.parent.joinpath(*p[2:])
        b=read(f,h)
        if h in (SCRIPT_SHA,RECEIPT_SHA,HELPER_SHA):
            data[h]=b
        if h==SCRIPT_SHA:
            script=f
    need(script is not None,"unique origin coefficient provider")
    z=loads(data[RECEIPT_SHA])
    w=z["determinant_ascending"]
    need(z["status"]=="PAID actual first-nine grade-seven rank on the stated origin chart"
         and (z["prime"],z["base_degree"],z["U_degree"],z["p_Psi_degree"])==(65537,38,4,2)
         and z["rank_sites"]=="physical 3..11"
         and z["O3_0_nonzero_in_residue"] and z["square_multiplier_nonzero_in_residue"]
         and not z["new_receiver_roots_adjoined"] and not z["rows_solved"]
         and 1<=len(w)<=38 and any(w) and all(type(a) is int and 0<=a<65537 for a in w),
         "authenticated observed origin rank; determinant not recomputed")
    old=data[SCRIPT_SHA]
    need(old.count(CUT)==1,"unique origin coefficient boundary")
    prefix=old.split(CUT,1)[0]
    need(len(prefix)==PREFIX_LEN and sha256(prefix).hexdigest()==PREFIX_SHA
         and prefix.count(RET)==1 and prefix.endswith(RET),"exact immutable origin coefficient prefix")
    lifted=prefix[:-len(RET)]+b"    return locals()\n"
    tree=parse(lifted.decode("utf-8"))
    need(tuple(v.name for v in tree.body if isinstance(v,FunctionDef))
         ==("need","read","inputs","original"),"only original provider; no determinant driver or main")
    env={"__name__":"_pinned_origin_coefficients_only","__file__":str(script)}
    exec(compile(tree,"<verified origin coefficients and one return adapter>","exec"),env)

    raw=data[HELPER_SHA]
    s,e=b"def det_repeat(",b"\ndef main("
    need(raw.count(s)==1 and raw.count(e)==1,"unique literal repeat determinant boundary")
    i=raw.index(s)
    fun=raw[i:raw.index(e,i+1)]
    need(len(fun)==DET_LEN and sha256(fun).hexdigest()==DET_SHA,"exact unchanged subset determinant")
    t=parse(fun.decode("utf-8"))
    need(len(t.body)==1 and isinstance(t.body[0],FunctionDef) and t.body[0].name=="det_repeat",
         "only one repeat subset determinant")
    h={}
    exec(compile(t,"<verified repeat subset determinant only>","exec"),h)
    return env,h["det_repeat"]


def repeat_primitive(env,K,a,Poly):
    # Original provider's actual Y=0 and its safe O3(0) scaling.
    must=env["need"]
    U,p=a["U"],a["pp"]
    x,dx,I,H,E=(a[k] for k in ("x","dx","I","Head","E"))
    Bo,T,f,marker,mm=(a[k] for k in ("Bo","T","f","P","mm"))
    Pi=x*Bo*T
    P0,P5=marker[0],marker[5]
    m,c=K.mul,K.c
    must(U.deg()==4 and p.deg()==2 and Pi.deg()==6 and a["w"] and a["kd"],
         "same residue support, square scale and O3(0) as the observed origin rank")
    must(m(a["A"],P0)==c(4,3) and m(a["A"],P5)==m(-176,K.pw(a["t"],5)),
         "true original marker endpoint and degree-five coefficient")

    # The actual h_* input: use b(0), even though the earlier clock is zero.
    h,b=dx*I,-(dx*H)
    d=m(P0,P5)
    r=Poly(K,[m(P5,b[0]),m(P0,b[6])])
    ps=b.scale(d)-marker*r
    qs=h.scale(d)+mm*r
    must(not ps[0] and ps.deg()<=5 and qs.deg()<=3 and r.deg()<=1
         and ps+marker*r==b.scale(d) and qs-mm*r==h.scale(d),
         "literal original invisible input and true scalar primitive")
    S=Poly(K,[0]+[m(ps[j],c(1,j+1)) for j in range(6)])
    must(not S[0] and Poly(K,[m(S[j+1],c(j+1)) for j in range(6)])==ps,
         "genuine S is the integral of its actual scalar input")
    ls=(S-marker.scale(m(S.eval(c(2)),c(-3,4)))).exact(dx,"filled original S division")
    As=(-(ls*a["fi"])).rem(Bo)
    den=Bo*x*x*dx
    must((a["ti"]*den).rem(T)==Poly(K,[1]),"true old safe late-fit unit")
    qphi=m(6*a["q"],a["iPhi"])  # cached original nonzero coefficient, no new inverse
    rhs=(a["Za"]*ls+a["GZ"]*As).rem(T).scale(-qphi)
    muS=(rhs*a["ti"]).rem(T)
    must((muS*den).rem(T)==rhs,"true original late S fit multiply-back")
    C,w=a["C"],a["w"]
    F3S=(I*(ls+f*As).exact(Bo,"true original S harmonic quotient")
         +E*As-C*muS).exact(T,"true original S late quotient")
    etaS=F3S[0]
    R=(F3S.scale(w)-a["O3"].scale(etaS)).exact(x,"true S fit at actual origin")
    must(F3S.deg()<=3 and R.deg()<=2,"genuine S cubic/quadratic degree cap")
    ap=a["Ap"].scale(qphi)

    def pair(l,aa,mu,eta):
        v=ap.scale(eta)-mu.scale(w)
        cc=aa.scale(w)-Bo.scale(eta)+v*a["dm"]
        kk=l.scale(w)+v*marker
        must(cc.deg()<=3 and kk.deg()<=6,"genuine old kernel output cap")
        return cc,kk

    cp,kp=pair(a["Lpsi"],a["Apsi"],a["mu"],a["eta"])
    cs,ks=pair(ls,As,muS,etaS)
    must(H*cp+I*kp==Pi*p and H*cs+I*ks==Pi*R,"same literal rank p and inert scaled primitive R")
    F=(cs*kp-cp*ks).exact(Pi,"original same-clock monic cubic division")
    must(F.deg()<=3,"actual repeat cubic cap")
    return U,p,R,F,ps.deg(),S.deg()


def timeout(_sig,_frame):
    raise TimeoutError("fixed one-branch physical repeat cap")


def main():
    need(len(sys.argv)==1 and __debug__,"one immutable repeat-only test")
    setrlimit(RLIMIT_CPU,(12,15))
    setrlimit(RLIMIT_AS,(448*2**20,448*2**20))
    signal(SIGALRM,timeout)
    alarm(18)
    import flint as fl
    need(fl.__version__=="0.9.0","same exact modular backend")
    env,det_repeat=inputs()
    try:
        p38,Poly,inv_linear,_=env["inputs"]()
        K=env["Base"](fl,p38)
        a=env["original"](K,Poly,inv_linear)
        U,p,R,F,ds,dS=repeat_primitive(env,K,a,Poly)
        w,ops=det_repeat(K,U,F)
        wire=lambda f:[K.wire(z) for z in f.a]
        result=dict(prime=65537,base_degree=38,rank_receipt_sha256=RECEIPT_SHA,
                    status=("EMPTY true physical X11=X12 in stated degree38 origin chart"
                            if w else "OPEN padded repeat determinant reduces to zero"),
                    proof="repeat only: unequal actual heads; nonzero newest tap",
                    determinant_ascending=K.wire(w),U_degree=U.deg(),p_Psi_degree=p.deg(),
                    R_degree=R.deg(),F_repeat_degree=F.deg(),
                    primitive_input_degree=ds,primitive_degree=dS,
                    subset_products=ops,base_products=K.products,scalar_inverses=len(K.cache),
                    U_wire=wire(U),p_Psi_wire=wire(p),R_inert_wire=wire(R),
                    distinct_test=False,rank_recomputed=False,stage_rows_solved=0)
    except env["Open"] as e:
        result=dict(status="OPEN guarded repeat witness",prime=65537,reason=str(e),
                    distinct_test=False,rank_recomputed=False,stage_rows_solved=0)
    out=dumps(result,sort_keys=True,separators=(",",":"))
    need(len(out.encode())+1<=8192,"bounded complete repeat receipt")
    print(out,flush=True)
    alarm(0)


if __name__=="__main__":
    main()
