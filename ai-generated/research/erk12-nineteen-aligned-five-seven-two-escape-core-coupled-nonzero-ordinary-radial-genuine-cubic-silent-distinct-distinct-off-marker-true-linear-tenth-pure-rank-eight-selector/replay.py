"""Held one pure rank-eight test on the authenticated linear-tenth support."""
from base64 import b64decode, b64encode
from hashlib import sha256
from json import loads, dumps
from pathlib import Path
from resource import RLIMIT_AS, RLIMIT_CPU, setrlimit
from signal import SIGALRM, alarm, signal
import sys
from zlib import compress, decompressobj

PIN_SHA = "7c92ea1905a14a0a9e004ac96429fb15ea22f911dd689b392d18da209129663f"
PIN_COUNT = 16
P1 = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-off-marker-true-tenth-linear-leader-drop-degree-three-projection-selector"
P3 = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-off-marker-true-tenth-linear-leader-drop-two-head-norm-selector"
PARTS = [["def d5(X):\n","def encode(p):\n",2247,"80a3966b6e6f1e489e3f992be3fba1597993b4f155aab7739e13023f689f5cd9"],["class Cubic:\n","def data(fl):\n",2447,"414f25e9d1f9ed9c52e1288a79e949f400b39e7fc1801e565a04004cdb88ae72"],["def data(fl):\n","    beta = h*c+2*d\n",2638,"9a9a5da1057d8c43af5740e06c09c53d0f53756678b85dd5ebb336437c29a320"]]
SRC_CAP = 256*1024
ZIP_CAP = 192*1024
OUT_CAP = 256*1024
SCOPE = "real separated off-marker RANK-TWO old square, new true linear tenth only"
R_HASH = "4a902f3a08804b58803a034351217b17f06d37ee7650a308bfe1fbe86f1ce698"
A_HASH = "356d9d8c937c5cda35672d2db1fb6365b63fe68eef2b0ddff5a7aaa0c552c5f0"
FORMAT = "zlib+base64 of ascending signed lowercase hex, one coefficient per LF"
EXPORT = "    return (C,Z,X,r,t,A,b,h,jh,eh,vh,v,c,d,TT,Za,Znum,phi,Xina,P0,P1,p2)\n"


def need(ok,msg):
    if not ok:
        raise ValueError(msg)


def read(path):
    with path.open("rb") as f:
        b=f.read(SRC_CAP+1)
    need(len(b)<=SRC_CAP,"fixed source cap: "+path.name)
    return b


def auth():
    here=Path(__file__).resolve().parent
    raw=read(here/"PINNED.tsv")
    need(sha256(raw).hexdigest()==PIN_SHA,"exact pin table")
    pins=[s.split("\t") for s in raw.decode("utf-8").splitlines()]
    need(len(pins)==PIN_COUNT and len({tuple(p) for p in pins})==PIN_COUNT,"fixed count of sources")
    keys={(P1,"receipt.json"),(P1,"replay.py"),(P3,"receipt.json")}
    out={}
    for h,x in pins:
        p=Path(x).parts
        need(len(p)==4 and p[:2]==("ai-generated","research")
             and all(w not in ("",".","..") for w in p),"exact sibling path")
        b=read(here.parent.joinpath(*p[2:]))
        need(sha256(b).hexdigest()==h,"exact parent: "+x)
        if p[2:] in keys:
            out[p[2:]]=b
    need(out.keys()==keys,"three active source payloads")
    return out[P1,"replay.py"],loads(out[P1,"receipt.json"]),loads(out[P3,"receipt.json"])


def fragment(s,spec):
    a,b,n,h=spec
    a,b=a.encode("ascii"),b.encode("ascii")
    need(s.count(a)==s.count(b)==1,"unique literal source slice")
    i=s.index(a)
    x=s[i:s.index(b,i+1)]
    need(len(x)==n and sha256(x).hexdigest()==h,"fixed exact coefficient fragment")
    return x


def kernel(s):
    ns={"need":need,"BITS":16384,"M_TERMS":5000,"MUL_CAP":84,"NORM_T":468}
    src=b"".join(fragment(s,p) for p in PARTS)+EXPORT.encode("ascii")
    exec(compile(src,"<fixed rank-eight coefficient slices only>","exec"),ns)
    return ns


def encode(p):
    return ("\n".join(format(int(c),"x") for c in p.coeffs())+"\n").encode("ascii")


def meta(p):
    raw=encode(p)
    return {"degree":p.degree(),"height_bits":abs(int(p.height_bits())),
            "wire_bytes":len(raw),"sha256":sha256(raw).hexdigest()}


def decode(Z,raw,n,d,h,m):
    need(len(raw)==n and sha256(raw).hexdigest()==h
         and (m["degree"],m["wire_bytes"],m["sha256"])==(d,n,h),"exact primitive input wire")
    a=raw.decode("ascii").split("\n")
    need(len(a)==d+2 and a[-1]=="","complete coefficient list")
    z=[]
    for c in a[:-1]:
        need(1<=len(c)<=1025,"input height")
        i=int(c,16)
        need(i.bit_length()<=4096 and format(i,"x")==c,"canonical signed hex")
        z.append(i)
    p=Z(z)
    need(bool(p) and p.content()==1 and p.leading_coefficient()>0
         and encode(p)==raw and meta(p)==m,"primitive input normalization")
    return p


def parent(Z,F,G):
    need(F["scope"]==G["scope"]==SCOPE and F["padded_r_degree"]==51
         and F["auxiliary_t_denominators"]==[]
         and G["removed_counting_multiplicity"]["degree"]==42
         and G["entirely_removed_geometric_support_degree"]==21
         and G["status"]=="NECESSARY SUPPORT ONLY","recognized exact old support")
    cap=G["remaining_capsule"]
    need(cap["format"]==FORMAT and len(cap["data"])<=ZIP_CAP,"fixed archived wire")
    z=decompressobj()
    raw=z.decompress(b64decode(cap["data"],validate=True),97431)
    need(len(raw)==97430 and z.eof and not z.unconsumed_tail and not z.unused_data,
         "one complete bounded compressed frame")
    R=decode(Z,raw,97430,413,R_HASH,G["remaining"])
    a=decode(Z,F["alpha3_hex_ascending"].encode("ascii"),118,13,A_HASH,F["alpha3_primitive"])
    return R,a


def attach_open(out,p):
    out["rank_not_certified_support"]=meta(p)
    wire=encode(p)
    need(len(wire)<=1024*1024,"fixed support-wire cap")
    s=b64encode(compress(wire,6)).decode("ascii")
    if len(s)<=ZIP_CAP:
        out["remaining_rank_guard_capsule"]={"format":FORMAT,"data":s}
    return out


def run(fl,old,F,G):
    k=kernel(old)
    C,Z,X,r,t,A,b,h,jh,eh,vh,v,c,d,TT,Za,Znum,phi,Xina,P0,P1,p2=k["data"](fl)
    mcap,slice_m,rcoeff,prim,exact_u=(k[n] for n in ("mcap","slice_m","rcoeff","prim","exact_u"))
    Ga=(X-2)*Xina+4*(X-1)*(2*vh*c*X-v*c*eh-2*c*Znum)
    need(Ga==2*(phi+2*(c*Za-v*(h*c+2*d)))*X*(X-2)+12*v*TT,
         "independent calibrated grade-seven consequence and sign")
    a0,a1,a2=slice_m(C,mcap(Ga,2,3,13,"scaled Gamma"),0,2)
    need(a0==-6*v*c*jh,"literal constant of the grade-seven evaluation")
    E=mcap(a0*P1*P1-a1*P0*P1+a2*P0*P0,0,9,39,"homogeneous true tenth rank evaluation")
    R,arec=parent(Z,F,G)
    cu=k["Cubic"](Z,p2)
    alpha,iscale=prim(Z,cu.alpha)
    need(alpha==arec and iscale==int(F["alpha3_integer_scale"],16)
         and R.gcd(alpha).degree()==0,"original cubic and already paid exact leader")
    ap=cu.powers(9)
    rr=rcoeff(Z,E,9,39)
    q=cu.reduce_hom(rr+(cu.zero,)*(10-len(rr)),ap)
    out={"scope":SCOPE,"tested":"actual pure rank on physical rows 3 through 10 only",
         "input_support":meta(R),"O_scale_X_r_t":k["mdeg"](E),
         "O_u_remainders":[meta(p) for p in q],
         "untouched":["genuinely new eleventh clock feasibility","actual rank nine",
                      "older eleventh repeats","true Q/T tenth repeats","quadratic tenth"]}
    if all(not p for p in q):
        out["status"]="OPEN: O evaluation identically zero on the cubic"
        out["native_t_products"]=cu.products
        return attach_open(out,R)
    n=cu.norm(q)
    need(bool(n) and n.degree()<=468 and abs(int(n.height_bits()))<=16384,"nonzero native rank norm")
    d=exact_u(n,cu.mul(ap[9],ap[9]),"exact padded rank resultant alpha^18 division")
    need(bool(d) and d.degree()<=234,"actual cap234 norm projection")
    primd,scale=prim(Z,d)
    g=R.gcd(primd)
    exact_u(R,g,"rank uncertainty divides earlier support")
    exact_u(primd,g,"rank uncertainty divides real O projection")
    out["O_norm"]=meta(n)
    out["O_padded_resultant"]=meta(primd)
    out["O_integer_scale"]=format(scale,"x")
    out["native_t_products"]=cu.products
    out["status"]="ACTUAL RANK EIGHT PAID ON STATED SUPPORT" if not g.degree() else "ACTUAL RANK EIGHT PAID OFF REPORTED GCD; GCD OPEN"
    return attach_open(out,g)


def timeout(_a,_b):
    raise TimeoutError("fixed cap; no validated rank result")


def main():
    need(len(sys.argv)==1 and __debug__,"one fixed true rank-eight gate")
    setrlimit(RLIMIT_CPU,(17,20))
    setrlimit(RLIMIT_AS,(384*2**20,384*2**20))
    signal(SIGALRM,timeout)
    alarm(23)
    old,F,G=auth()
    import flint
    need(flint.__version__=="0.9.0","fixed exact FLINT interface")
    print("true-linear rank-eight: all canonical pins checked",file=sys.stderr,flush=True)
    result=run(flint,old,F,G)
    out=dumps(result,separators=(",",":"),sort_keys=True)
    need(len(out.encode("utf-8"))+1<=OUT_CAP,"fixed result cap")
    print(out,flush=True)
    alarm(0)


if __name__=="__main__":
    main()
