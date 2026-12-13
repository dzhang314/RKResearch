"""Held: one exact same-receiver read on only the degree-52 rank-uncertain support."""
from base64 import b64decode, b64encode
from hashlib import sha256
from json import loads, dumps
from pathlib import Path
from resource import RLIMIT_AS, RLIMIT_CPU, setrlimit
from signal import SIGALRM, alarm, signal
import sys
from zlib import compress, decompressobj

PIN_SHA = "fa0c42108a8fcef39996cf13ad245824eadea7a01de23c685a56185bfb2570f4"
PIN_COUNT = 23
P1,P3,P76,P8 = ["erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-off-marker-true-tenth-linear-leader-drop-degree-three-projection-selector","erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-off-marker-true-tenth-linear-leader-drop-two-head-norm-selector","erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-off-marker-true-linear-tenth-eleventh-repeat-degree76-same-receiver-selector","erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-off-marker-true-linear-tenth-pure-rank-eight-selector"]
PARTS = [[0,"def d5(X):\n","def encode(p):\n",2247,"80a3966b6e6f1e489e3f992be3fba1597993b4f155aab7739e13023f689f5cd9"],[0,"class Cubic:\n","def data(fl):\n",2447,"414f25e9d1f9ed9c52e1288a79e949f400b39e7fc1801e565a04004cdb88ae72"],[0,"def data(fl):\n","    return (C,Z,X,r,t,z,dx,f,A,b,h,qh,eh,jh,vh,v,c,d,TT,Tcols,\n",3772,"9b5d95ec395585711d3a358419a7aabdf7dae9540bd48079202df936a61cdb34"],[1,"    dx = X-2\n","    for H, label in ((Ig,",156,"d2f72b9e4f49d5e9417a6eb0654f7c86a012f1abb791fef69a0c42e153b4e4b1"],[2,"class Field:\n","def positive_primitive(K,p):\n",7466,"460e237780ef640acea70050190e1cd091f653d8213583b7ccbf4d6eddb4b86d"],[3,"    Ga=(X-2)*Xina","    R,arec=parent(Z,F,G)\n",399,"f81212a294a06f6a8971d1acf521990a3e5dec022fbc6cd659542cbab02bd39e"],[2,"def wire(p):\n","def primitive(p):\n",266,"f329417dce22d01525bf8746946c51bf3951523de819636e31d1a58609b0b9f4"]]
SCOPE = "real separated off-marker RANK-TWO old square, new true linear tenth only"
R_HASH = "76b6bc43f8fa08d87d54b14ac64c07510736d9b94010449538b52abff4ae26a4"
R413_HASH = "4a902f3a08804b58803a034351217b17f06d37ee7650a308bfe1fbe86f1ce698"
FORMAT = "zlib+base64 of ascending signed lowercase hex, one coefficient per LF"
NAMES = ("C Z X r t z dx f A B b h qh eh jh vh v c d TT Tcols Dm mn Dn Jn Qh Bo w3 "
         "Znum phi La P0 P1 P2 p2 old_minor O0 O1 Za Xina").split()
REQUIRED = ("C Z X r t A b h jh eh vh v c d TT Za Znum phi Xina P0 P1 p2").split()
SCALAR_GUARDS = ("z h c d phi jh qh Dm old_minor P0 P1").split()
SRC_CAP = 256*1024
OUT_CAP = 192*1024
WIRE_BUDGET = 112*1024
FIELD_HEIGHT = 65536
PROD_CAP = 36000


class Limit(Exception):
    pass


def need(ok,why):
    if not ok:
        raise ValueError(why)


def log(why):
    print("rank-eight same-r-52:",why,file=sys.stderr,flush=True)


def read(path):
    with path.open("rb") as f:
        b=f.read(SRC_CAP+1)
    need(len(b)<=SRC_CAP,"fixed input read cap: "+path.name)
    return b


def auth():
    here=Path(__file__).resolve().parent
    raw=read(here/"PINNED.tsv")
    need(sha256(raw).hexdigest()==PIN_SHA,"exact pin table")
    pins=[s.split("\t") for s in raw.decode("utf-8").splitlines()]
    need(len(pins)==PIN_COUNT and len({p[1] for p in pins})==PIN_COUNT,"exact distinct pin paths")
    keys={(P1,"replay.py"),(P1,"receipt.json"),(P3,"replay.py"),
          (P76,"replay.py"),(P8,"replay.py"),(P8,"receipt.json")}
    got={}
    for h,x in pins:
        p=Path(x).parts
        need(len(p)==4 and p[:2]==("ai-generated","research")
             and all(w not in ("",".","..") for w in p),"exact sibling path")
        b=read(here.parent.joinpath(*p[2:]))
        need(sha256(b).hexdigest()==h,"exact parent bytes: "+x)
        if p[2:] in keys:
            got[p[2:]]=b
    need(got.keys()==keys,"all active sources")
    return [got[p,"replay.py"] for p in (P1,P3,P76,P8)],loads(got[P1,"receipt.json"]),loads(got[P8,"receipt.json"])


def cut(src,p):
    i,a,b,n,h=p
    raw=src[i]
    a,b=a.encode("ascii"),b.encode("ascii")
    need(raw.count(a)==raw.count(b)==1,"unique literal source fragment")
    z=raw.index(a)
    q=raw[z:raw.index(b,z+1)]
    need(len(q)==n and sha256(q).hexdigest()==h,"fixed fragment bytes")
    return q


def kernel(src):
    ns={"need":need,"log":log,"Limit":Limit,"sha256":sha256,
        "b64encode":b64encode,"compress":compress,"FIELD_HEIGHT":FIELD_HEIGHT,
        "PROD_CAP":PROD_CAP,"BITS":16384,"M_TERMS":22000,"MUL_CAP":84,"NORM_T":468}
    n=tuple(dict.fromkeys(NAMES))
    data_tail="    return {"+",".join(repr(x)+":"+x for x in n)+"}\n"
    hp="def pairs(X,r,A,b,h,qh,jh,vh,v,c,d,T,Dm,Dn,Jn,Znum,phi,La):\n"
    gp=("def rank_E(U):\n    "+",".join(REQUIRED)+"=(U[x] for x in "
        +repr(tuple(REQUIRED))+")\n")
    b=b"".join(cut(src,p) for p in PARTS[:3])+data_tail.encode("ascii")
    b+=hp.encode("ascii")+cut(src,PARTS[3])+b"    return Ig,Gg,Ip,Gp\n"
    b+=cut(src,PARTS[6])+cut(src,PARTS[4])+gp.encode("ascii")+cut(src,PARTS[5])+b"    return E\n"
    exec(compile(b,"<seven checked coefficient and exact field fragments only>","exec"),ns)
    return ns


def decode(Z,L):
    need(L["tested"]=="actual pure rank on physical rows 3 through 10 only"
         and L["scope"]==SCOPE and L["input_support"]["sha256"]==R413_HASH
         and L["status"]=="ACTUAL RANK EIGHT PAID OFF REPORTED GCD; GCD OPEN"
         and L["O_padded_resultant"]["degree"]==194,"literal observed rank support scope")
    q=L["remaining_rank_guard_capsule"]
    need(q["format"]==FORMAT and len(q["data"])<=4096,"compact rank support codec")
    z=decompressobj()
    b=z.decompress(b64decode(q["data"],validate=True),1533)
    need(len(b)==1532 and sha256(b).hexdigest()==R_HASH and z.eof
         and not z.unconsumed_tail and not z.unused_data,"exact one compressed rank support frame")
    text=b.decode("ascii").split("\n")
    need(len(text)==54 and text[-1]=="","literal ascending degree-52 coefficients")
    cs=[int(a,16) for a in text[:-1]]
    need(all(v.bit_length()<=151 and format(v,"x")==a for v,a in zip(cs,text)),
         "canonical signed size-limited coefficient wire")
    p=Z(cs)
    need(bool(p) and p.degree()==52 and p.leading_coefficient()>0
         and p.content()==1,"primitive degree-52 normalization")
    return p


def scalar_horner(K,div,coeff,a_inv,mod):
    y=[]
    for v in reversed(coeff):
        y=[K.lift(v)]+[K.mul(u,a_inv) for u in y]
        y=div(K,y,mod)[1]
    return y


def nonlinear_guard_split(k,K,tab,R,alpha_inv):
    """Only proved nonzero scalars; every deletion is a monic gcd factor."""
    div,gcd=k["updiv"],k["ugcd"]
    tests=[("r",[K.Z([0]),K.Z([1])])]
    for n in SCALAR_GUARDS:
        need(len(tab[n])==1,"literal receiver-only guard "+n)
        tests.append((n,tab[n][0]))
    removed=[]
    for n,q in tests:
        # Any linear remainder is handled directly by the vetted original same-r packet.
        if len(R)<=2:
            break
        qbar=scalar_horner(K,div,q,alpha_inv,R)
        g=gcd(K,R,qbar)
        if len(g)>1:
            left,rem=div(K,R,g)
            need(not rem and left and left[-1]==K.one and gcd(K,left,g)==[K.one],
                 "squarefree support split, original scalar guard: "+n)
            removed.append([n,len(g)-1])
            R=left
    return R,removed


def exact_factors(Z,R):
    content,terms=R.factor()
    rebuilt=Z([content])
    listed=[]
    sep=Z([1])
    for f,e in terms:
        e=int(e)
        need(e>=1 and f.degree()>0 and f.content()==1,"primitive exact irreducible factor")
        rebuilt=rebuilt*f**e
        F=f if f.leading_coefficient()>0 else -f
        need(F.gcd(sep).degree()==0,"distinct irreducible scale support")
        listed.append((F,e))
        sep=sep*F
    need(rebuilt==R and 1<=len(listed)<=52
         and sum(F.degree()*e for F,e in listed)==52,"degree-52 full factor multiply-back")
    return sorted(listed,key=lambda z:(z[0].degree(),tuple(map(int,z[0].coeffs()))))


def assess(fl,k,U,R,W,rep,tab):
    Field,receiver,wire,field_tables,wire_field,old_and_tenth=(k[n] for n in
      ("Field","receiver","wire","field_tables","wire_field","old_and_tenth"))
    factors=exact_factors(U["Z"],R)
    log("degree-52 exact factorization verified: "+str([(F.degree(),e) for F,e in factors]))
    out=[]
    count=[0]
    budget=[WIRE_BUDGET]
    for i,(F,e) in enumerate(factors):
        row={"t_factor_hex":wire(F).decode("ascii"),"t_degree":F.degree(),"t_multiplicity":e}
        K=Field(fl,F,count)
        try:
            al=K.lift(U["p2"][3])
            need(bool(al),"paid true cubic leader in each same-scale field")
            g,rad=receiver(K,W,rep)
            row["u_gcd_degree"]=len(g)-1
            row["u_radical_degree"]=len(rad)-1
            al_inv=K.inv(al)
            rad,removed=nonlinear_guard_split(k,K,tab,rad,al_inv)
            row["u_deg_after_proved_guard_splits"]=len(rad)-1
            row["nonlinear_guard_deletions"]=removed
            if len(rad)==1:
                row["status"]="EXCLUDED: every O-zero same-r point violates a paid guard"
            elif len(rad)>2:
                row["status"]="OPEN: nonlinear same-r radical"
                wire_field(row,"u_remaining_radical",rad,budget)
            else:
                r=K.mul(-rad[0],al_inv)
                reads=field_tables(K,tab,r)
                need(not reads["P2"][0] and not reads["E"][0],
                     "direct same-r original P2 and homogeneous O equation")
                status,disc,Y=old_and_tenth(K,reads,r,row)
                if status.startswith("EXCLUDED"):
                    row["status"]=status
                else:
                    need(bool(Y) and disc is not None,"literal old/tenth status reconciliation")
                    row["status"]="OPEN: both original tenth squares vanish; no sign or alternate rank test"
                    wire_field(row,"r_and_Y_linear",[r,Y],budget)
        except Limit as err:
            row["status"]="OPEN: exact field budget"
            row["open_reason"]=str(err)
        out.append(row)
        log("factor "+str(i+1)+"/"+str(len(factors))+": degree "+str(F.degree())+"; "+row["status"])
    kept=[i for i,x in enumerate(out) if x["status"].startswith("OPEN")]
    cut=[i for i,x in enumerate(out) if x["status"].startswith("EXCLUDED")]
    need(sorted(kept+cut)==list(range(len(out))),"complete factor status partition")
    return {"factors":out,"field_products":count[0],"open_factors_zero_based":kept,
            "remaining_uncertified_scale_degree_counting_multiplicity":
              sum(out[i]["t_degree"]*out[i]["t_multiplicity"] for i in kept),
            "remaining_uncertified_geometric_scale_degree":sum(out[i]["t_degree"] for i in kept),
            "status":("ACTUAL RANK EIGHT PAID ALSO ON THE DEGREE-52 SUPPORT" if not kept
                      else "ACTUAL RANK EIGHT PAID OFF REMAINING OPEN FACTORS")}


def run(fl,src,F,L):
    k=kernel(src)
    U=k["data"](fl)
    Z=U["Z"]
    E=k["rank_E"](U)
    R=decode(Z,L)
    need(k["zmeta"](R)==L["rank_not_certified_support"]
         and k["mdeg"](E)==tuple(L["O_scale_X_r_t"]),"exact physical selector shape and archived support")
    cu=k["Cubic"](Z,U["p2"])
    a,i=k["prim"](Z,cu.alpha)
    need(k["zmeta"](a)==F["alpha3_primitive"]
         and k["wire"](a).decode("ascii")==F["alpha3_hex_ascending"]
         and i==int(F["alpha3_integer_scale"],16),"same observed actual cubic degree-three leader")
    t=Z([0,1])
    b=528*t**4-528*t**3+180*t*t-24*t+1
    pure=t*k["d5"](t)*k["d5"](2*t)*b
    need(R.gcd(cu.alpha).degree()==R.gcd(pure).degree()==0,
         "disjoint original cubic leader and all four paid pure scales")
    ac=k["rcoeff"](Z,E,9,39)
    rep=cu.reduce_hom(ac+(cu.zero,)*(10-len(ac)),cu.powers(9))
    need([k["zmeta"](a) for a in rep]==L["O_u_remainders"],"three exact observed O coefficient wires")
    tab=k["tables"](k,U,E)
    out=assess(fl,k,U,R,cu.cb+(cu.one,),rep,tab)
    out["exact_scope"]=SCOPE+"; original O evaluation uncertain, actual same r only"
    out["input"]=L["rank_not_certified_support"]
    out["native_t_products"]=cu.products
    out["untouched"]=["Psi alternative","real sign counts","physical stage eleven or twelve",
                      "genuine quadratic tenth","old Q/T tenth repeats","unrestricted ERK12"]
    return out


def timeout(_a,_b):
    raise TimeoutError("fixed cap, no validated complete result")


def main():
    need(len(sys.argv)==1 and __debug__,"only the authenticated degree-52 rank support")
    setrlimit(RLIMIT_CPU,(35,39))
    setrlimit(RLIMIT_AS,(512*2**20,512*2**20))
    signal(SIGALRM,timeout)
    alarm(42)
    src,F,L=auth()
    import flint
    need(flint.__version__=="0.9.0","fixed exact FLINT interface")
    log("all source pins authenticated")
    b=dumps(run(flint,src,F,L),separators=(",",":"),sort_keys=True)
    need(len(b.encode("utf-8"))+1<=OUT_CAP,"fixed complete output cap")
    print(b,flush=True)
    alarm(0)


if __name__=="__main__":
    main()
