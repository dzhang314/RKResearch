"""Held: exact same-r recovery and original tenth reads, only repeat support degree 76."""
from base64 import b64decode, b64encode
from hashlib import sha256
from json import loads, dumps
from pathlib import Path
from resource import RLIMIT_AS, RLIMIT_CPU, setrlimit
from signal import SIGALRM, alarm, signal
import sys
from zlib import compress, decompressobj

PIN_SHA = "f5a8493399df1d2b386fd5e3f68af237ea844893cb9cda17a7e1302c20f498e6"
PIN_COUNT = 14
P1 = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-off-marker-true-tenth-linear-leader-drop-degree-three-projection-selector"
P3 = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-off-marker-true-tenth-linear-leader-drop-two-head-norm-selector"
P4 = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-off-marker-true-linear-tenth-eleventh-repeat-selector"
PARTS = [["def d5(X):\n","def encode(p):\n",2247,"80a3966b6e6f1e489e3f992be3fba1597993b4f155aab7739e13023f689f5cd9"],["class Cubic:\n","def data(fl):\n",2447,"414f25e9d1f9ed9c52e1288a79e949f400b39e7fc1801e565a04004cdb88ae72"],["def data(fl):\n","    return (C,Z,X,r,t,z,dx,f,A,b,h,qh,eh,jh,vh,v,c,d,TT,Tcols,\n",3772,"9b5d95ec395585711d3a358419a7aabdf7dae9540bd48079202df936a61cdb34"],["    Ig,Ip = k[\"head\"]","    log(\"original moment coefficient and homogeneous repeat read formed\")\n",606,"b57f25f9ad6943b28d49f06d061f9af63812178fcab8234fbfc95bd63a298911"]]
HEAD = ["    dx = X-2\n","    for H, label in ((Ig,",156,"d2f72b9e4f49d5e9417a6eb0654f7c86a012f1abb791fef69a0c42e153b4e4b1"]
SCOPE = "real separated off-marker RANK-TWO old square, new true linear tenth only"
R_HASH = "6de8398e55f27ea3d1e707476b3eaf9ecd995574f853670e293477c20ed99f0e"
FORMAT = "zlib+base64 of ascending signed lowercase hex, one coefficient per LF"
SRC = 256*1024
OUT = 512*1024
WIRE_BUDGET = 320*1024
FIELD_HEIGHT = 65536
REAL_HEIGHT = 24576
PROD_CAP = 48000
NAMES = ("C Z X r t z dx f A B b h qh eh jh vh v c d TT Tcols Dm mn Dn Jn Qh Bo w3 "
         "Znum phi La P0 P1 P2 p2 old_minor O0 O1 N0 Xina").split()
E_ARGS = ("C Z X r t A b h qh jh vh v c d TT Dm Dn Jn Znum phi La N0 Xina P0 P1").split()


class Limit(Exception):
    pass


def need(ok, why):
    if not ok:
        raise ValueError(why)


def log(what):
    print("same-r-76-repeat:",what,file=sys.stderr,flush=True)


def read(path):
    with path.open("rb") as f:
        b = f.read(SRC+1)
    need(len(b)<=SRC,"fixed source cap: "+path.name)
    return b


def auth():
    here = Path(__file__).resolve().parent
    data = read(here/"PINNED.tsv")
    need(sha256(data).hexdigest()==PIN_SHA,"exact pin list")
    rows = [l.split("\t") for l in data.decode("utf-8").splitlines()]
    need(len(rows)==PIN_COUNT and len({tuple(x) for x in rows})==PIN_COUNT,"fixed pin count")
    active = {(P1,"replay.py"),(P3,"replay.py"),(P4,"replay.py"),(P4,"receipt.json")}
    out = {}
    for h,p in rows:
        q = Path(p).parts
        need(len(q)==4 and q[:2]==("ai-generated","research")
             and all(x not in ("",".","..") for x in q),"fixed sibling path")
        b = read(here.parent.joinpath(*q[2:]))
        need(sha256(b).hexdigest()==h,"exact parent bytes: "+p)
        if q[2:] in active:
            out[q[2:]]=b
    need(out.keys()==active,"all active parents")
    return out[P1,"replay.py"],out[P3,"replay.py"],out[P4,"replay.py"],loads(out[P4,"receipt.json"])


def cut(raw,s):
    a,b,n,h=s
    a,b=a.encode("ascii"),b.encode("ascii")
    need(raw.count(a)==raw.count(b)==1,"single exact source slice")
    i=raw.index(a)
    q=raw[i:raw.index(b,i+1)]
    need(len(q)==n and sha256(q).hexdigest()==h,"exact coefficient fragment")
    return q


def kernel(old,head,eread):
    env={"need":need,"log":log,"BITS":16384,"M_TERMS":22000,"MUL_CAP":160,"NORM_T":807}
    data_tail="    return {"+",".join(repr(k)+":"+k for k in NAMES)+"}\n"
    head_start="def pairs(X,r,A,b,h,qh,jh,vh,v,c,d,T,Dm,Dn,Jn,Znum,phi,La):\n"
    head_tail="    return Ig,Gg,Ip,Gp\ndef head(*a):\n    q=pairs(*a)\n    return q[0],q[2]\n"
    e_start=("def e_shape(k,U):\n    "+",".join(E_ARGS)+"=(U[x] for x in "+repr(tuple(E_ARGS))
             +")\n    mcap,slice_m=k['mcap'],k['slice_m']\n")
    b=b"".join(cut(old,p) for p in PARTS[:3])+data_tail.encode("ascii")
    b+=head_start.encode("ascii")+cut(head,HEAD)+head_tail.encode("ascii")
    b+=e_start.encode("ascii")+cut(eread,PARTS[3])+b"    return E\n"
    exec(compile(b,"<fixed same-r coefficient pieces only>","exec"),env)
    return env


def wire(p):
    return ("\n".join(format(int(x),"x") for x in p.coeffs())+"\n").encode("ascii")


def zmeta(p):
    b=wire(p)
    return {"degree":p.degree(),"height_bits":abs(int(p.height_bits())),
            "sha256":sha256(b).hexdigest(),"wire_bytes":len(b)}


def primitive(p):
    return bool(p) and p.leading_coefficient()>0 and p.content()==1


def parent(Z,O):
    need(O["scope"]==SCOPE and O["status"]=="REPEAT SUPPORT ONLY"
         and O["tested_only"]=="true physical X11=X10"
         and O["E_padded_resultant"]["degree"]==340,"literal published repeat scope")
    b=O["necessary_repeat_capsule"]
    need(b["format"]==FORMAT and len(b["data"])<=4096,"fixed receipt wire codec")
    z=decompressobj()
    raw=z.decompress(b64decode(b["data"],validate=True),3210)
    need(len(raw)==3209 and sha256(raw).hexdigest()==R_HASH
         and z.eof and not z.unconsumed_tail and not z.unused_data,"exact compact degree-76 wire")
    a=raw.decode("ascii").split("\n")
    need(len(a)==78 and a[-1]=="","full ascending coefficients")
    vals=[int(y,16) for y in a[:-1]]
    need([format(v,"x") for v in vals]==a[:-1],"literal signed encoding")
    f=Z(vals)
    need(primitive(f) and wire(f)==raw and zmeta(f)==O["necessary_repeat_support"],
         "exact input polynomial and scale")
    return f


class Field:
    def __init__(self,fl,fac,counter):
        self.Z,self.P=fl.fmpz_poly,fl.fmpq_poly
        self.zero,self.one=self.P([0]),self.P([1])
        p=self.P(list(fac.coeffs()))
        self.f=p/p.leading_coefficient()
        self.deg=fac.degree()
        self.counter=counter

    def height(self,a):
        return max(abs(int(a.numer().height_bits())),int(a.denom()).bit_length())

    def red(self,a):
        if a.degree()>=self.deg:
            a=a%self.f
        if self.height(a)>FIELD_HEIGHT:
            raise Limit("field coefficient height")
        return a

    def lift(self,z):
        return self.red(self.P(list(z.coeffs())))

    def mul(self,a,b):
        if self.counter[0]>=PROD_CAP:
            raise Limit("total reduced field products")
        self.counter[0]+=1
        return self.red(a*b)

    def prod(self,*args):
        y=self.one
        for a in args:
            y=self.mul(y,a)
        return y

    def inv(self,p):
        need(bool(p),"no zero coefficient inverse")
        g,a,b=p.xgcd(self.f)
        need(bool(g) and g.degree()==0 and a*p+b*self.f==g,"paid exact field Bezout inverse")
        q=self.red(a/g[0])
        need(self.mul(q,p)==self.one,"exact field inverse multiply-back")
        return q

    def eval(self,a,x):
        y=self.zero
        for c in reversed(a):
            y=self.mul(y,x)+c
        return self.red(y)


def strip(a):
    a=list(a)
    while a and not a[-1]:
        a.pop()
    return a


def umul(K,a,b):
    if not a or not b:
        return []
    c=[K.zero]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]=c[i+j]+K.mul(x,y)
    return strip(c)


def updiv(K,a,b):
    a,b=strip(a),strip(b)
    need(bool(b),"nonzero small receiver divisor")
    if len(a)<len(b):
        return [],a
    w=a[:]
    q=[K.zero]*(len(a)-len(b)+1)
    bi=K.one if b[-1]==K.one else K.inv(b[-1])
    for i in range(len(q)-1,-1,-1):
        q[i]=K.mul(w[i+len(b)-1],bi)
        for j,bj in enumerate(b):
            w[i+j]=w[i+j]-K.mul(q[i],bj)
    need(all(not x for x in w[len(b)-1:]),"small receiver long division")
    r=strip(w[:len(b)-1])
    h=umul(K,strip(q),b)
    back=[K.zero]*len(a)
    for i,x in enumerate(h):
        back[i]=back[i]+x
    for i,x in enumerate(r):
        back[i]=back[i]+x
    need(back==a,"small receiver division full multiply-back")
    return strip(q),r


def ugcd(K,a,b):
    a,b=strip(a),strip(b)
    aa,bb=a[:],b[:]
    need(bool(a) or bool(b),"nonzero receiver pair")
    for _ in range(5):
        if not b:
            break
        a,b=b,updiv(K,a,b)[1]
    need(not b and bool(a),"bounded receiver Euclid")
    ai=K.one if a[-1]==K.one else K.inv(a[-1])
    q=[K.mul(ai,x) for x in a]
    need(q[-1]==K.one and not updiv(K,aa,q)[1] and not updiv(K,bb,q)[1],
         "exact monic receiver gcd divides both")
    return q


def receiver(K,monic,E):
    W=[K.lift(a) for a in monic]
    need(len(W)==4 and W[-1]==K.one,"actual monic transformed u cubic")
    full=ugcd(K,W,[K.lift(a) for a in E])
    need(len(full)>=2,"projected t factor must have a finite P2/E witness")
    gd=[i*full[i] for i in range(1,len(full))]
    rep=ugcd(K,full,gd)
    rad,rem=updiv(K,full,rep)
    need(not rem and len(rad)>=2 and rad[-1]==K.one,"squarefree receiver support")
    return full,rad


def fwire(p):
    return (format(int(p.denom()),"x")+"\n").encode("ascii")+wire(p.numer())


def wire_field(out,name,polys,budget):
    raw=b"\n".join(fwire(p) for p in polys)
    entry={"sha256":sha256(raw).hexdigest(),"wire_bytes":len(raw),
           "degrees":[p.degree() for p in polys]}
    if len(raw)<=1024*1024:
        data=b64encode(compress(raw,6)).decode("ascii")
        if len(data)<=budget[0]:
            budget[0]-=len(data)
            entry["zlib_base64"]=data
    out[name]=entry


def tables(k,U,E):
    C,Z=U["C"],U["Z"]
    args=("X r A b h qh jh vh v c d TT Dm Dn Jn Znum phi La").split()
    Ig,Gg,Ip,Gp=k["pairs"](*(U[n] for n in args))
    src={n:U[n] for n in ("z h c d phi jh qh eh Dm P0 P1 Qh TT Znum mn Jn f Bo old_minor").split()}
    src.update({"Ig":Ig,"Gg":Gg,"Ip":Ip,"Gp":Gp,"P2":U["P2"],"E":E})
    for i,O in enumerate((U["O0"],U["O1"])):
        for j,z in enumerate(O):
            src["O"+str(i)+str(j)]=z
    out={}
    for name,p in src.items():
        dx,dr,dt=k["mdeg"](p)
        need(dx<=3 and dr<=20 and dt<=72,"small receiver table "+name)
        out[name]=[k["rcoeff"](Z,q,20,72) for q in k["slice_m"](C,p,0,max(0,dx))]
    return out


def field_tables(K,tab,r):
    return {name:[K.eval([K.lift(x) for x in rr],r) for rr in rows] for name,rows in tab.items()}


def indexes(q):
    return q+[q[0]-q[0]]*(3-len(q))


def old_and_tenth(K,U,r,out):
    s={n:v[0] for n,v in U.items() if len(v)==1}
    M=K.prod
    zero=K.zero
    q0,q1,q2=indexes(U["Qh"])
    t0,t1,t2=indexes(U["TT"])
    z0,z1,_=indexes(U["Znum"])
    Qd=M(q1,q1)-4*M(q0,q2)
    Td=M(t1,t1)-4*M(t0,t2)
    v1=M(q2,t0)-M(q0,t2)
    v2=M(q2,t1)-M(q1,t2)
    v3=M(q1,t0)-M(q0,t1)
    sep=M(v1,v1)-M(v2,v3)
    zn=M(t2,z0,z0)-M(t1,z0,z1)+M(t0,z1,z1)
    O0,O1=([s["O"+str(i)+str(j)] for j in range(3)] for i in range(2))
    a0,b0,c0=O0
    a1,b1,c1=O1
    det=M(b0,c1)-M(b1,c0)
    need(det==s["old_minor"],"same literal old nonsingular-square guard")
    kgap=M(a0,c1)-M(a1,c0)+4*det
    guards=[("r",r),("r_not_2",s["z"]),("h",s["h"]),("C_p",s["c"]),("D_p",s["d"]),
            ("Phi_numerator",s["phi"]),("j_h",s["jh"]),("Q_at_2",s["qh"]),("D_m",s["Dm"]),
            ("Q_at_0",q0),("Q_at_1",q0+q1+q2),("Q_leader",q2),
            ("T_at_0",t0),("T_at_1",t0+t1+t2),("T_at_2",t0+2*t1+4*t2),("T_leader",t2),
            ("Q_T_separation",sep),("old_Z_s_norm",zn),("Q_discriminant",Qd),("T_discriminant",Td),
            ("old_square_det",det),("V5_gap",kgap),("linear_constant",s["P0"]),("linear_slope",s["P1"])]
    bad=[name for name,value in guards if not value]
    if not a0 and not a1:
        bad.append("nonzero_square_coupling")
    out["zero_old_guards"]=bad
    if bad:
        return "EXCLUDED by exact old guard",None,None
    Y=K.mul(-s["P0"],K.inv(s["P1"]))
    need(bool(Y),"actual linear receiver nonzero")
    yq,yt=K.eval(U["Qh"],Y),K.eval(U["TT"],Y)
    ybad=[n for n,g in (("Y_not_1",Y-1),("Y_not_2",Y-2),("Q_at_Y",yq),("T_at_Y",yt)) if not g]
    out["zero_new_clock_guards"]=ybad
    if ybad:
        return "EXCLUDED by actual new-clock guard",None,Y
    I1,G1,I2,G2=(K.eval(U[n],Y) for n in ("Ig","Gg","Ip","Gp"))
    dx=Y-2
    Ym1=Y-1
    ff=K.eval(U["f"],Y)
    boh=K.eval(U["Bo"],Y)
    need(boh==M(Ym1,yq),"same literal harmonic factor at receiver")
    Dm=s["Dm"]
    mn,jn=(K.eval(U[n],Y) for n in ("mn","Jn"))
    qh,jh,h,eh=(s[n] for n in ("qh","jh","h","eh"))
    gam=15*qh+6*(4*h-eh)
    Lb,Le=-3*M(qh,Y)-M(gam,dx),2*M(qh,dx)
    Rb=-M(Ym1,M(9*qh+6*h,Y)-3*jh+M(gam,3*Y-7))
    Re=2*M(Ym1,M(qh,3*Y-7)+yq)
    Fb,Fe=6*M(Y,Y),2*ff
    def test(I,G):
        H=M(h,ff,I)+M(boh,G)
        def read(L,R,F):
            return M(h,I,M(I,4*M(h,Dm,F)+M(dx,jn,L))+M(G,4*M(Dm,R)-4*M(mn,L)))
        a,b,c=24*M(Dm,H,M(qh,G)+4*M(h,I)),read(Lb,Rb,Fb),read(Le,Re,Fe)
        return M(a,det)-M(b,M(a0,c1)-M(a1,c0))+M(c,M(a0,b1)-M(a1,b0))
    v1,v2=test(I1,G1),test(I2,G2)
    out["original_tenth_square_reads_zero"]=[not v1,not v2]
    if v1 or v2:
        return "EXCLUDED by original same-r tenth square",None,Y
    return "LINEAR SAME-R: both original tenth cuts paid",(Qd,Td),Y


def positive_primitive(K,p):
    need(bool(p),"nonzero signed polynomial")
    z=p.numer()
    c=z.content()
    u,r=divmod(z,K.Z([c]))
    need(c>0 and not r and u*c==z,"positive signed-query normalization")
    q=K.P(list(u.coeffs()))
    den=p.denom()
    need(den>0 and q*c==p*den,"sign-preserving exact scalar multiply-back")
    if K.height(q)>REAL_HEIGHT:
        raise Limit("signed-chain height")
    return q


def taq(K,g,counter):
    f=K.f
    r=K.mul(f.derivative(),g)
    need(bool(r),"nonzero signed-pair numerator")
    ps=[f,positive_primitive(K,r)]
    while ps[-1].degree()>0:
        if counter[0]>=480:
            raise Limit("signed-chain total")
        counter[0]+=1
        d,r=divmod(ps[-2],ps[-1])
        need(bool(r) and d*ps[-1]+r==ps[-2] and r.degree()<ps[-1].degree(),
             "exact signed strict Euclidean descent")
        ps.append(positive_primitive(K,-r))
    def variations(minus):
        v=[(1 if p.leading_coefficient()>0 else -1)*(-1 if minus and p.degree()%2 else 1)
           for p in ps]
        return sum(x!=y for x,y in zip(v,v[1:]))
    return variations(True)-variations(False)


def signs(K,Q,T,counter):
    if K.deg>24:
        raise Limit("real counts held for factor degree above 24")
    one=K.one
    n,dq,dt,dqt=[taq(K,z,counter) for z in (one,Q,T,K.mul(Q,T))]
    counts=[n+dq+dt+dqt,n+dq-dt-dqt,n-dq+dt-dqt,n-dq-dt+dqt]
    need(0<=n<=K.deg and (K.deg-n)%2==0 and all(x>=0 and x%4==0 for x in counts)
         and sum(counts)==4*n,"literal simultaneous sign parity/count")
    return [n,dq,dt,dqt],dict(zip(("++","+-","-+","--"),(c//4 for c in counts)))


def factor_rows(fl,R,p2,monic,E,tab):
    Z=fl.fmpz_poly
    unit,flist=R.factor()
    raw=Z([unit])
    rows=[]
    for F,m in flist:
        e=int(m)
        need(1<=e<=76 and F.degree()>0 and F.content()==1,"literal primitive irreducible factor")
        raw=raw*F**e
        F=F if F.leading_coefficient()>0 else -F
        rows.append((F,e))
    rows.sort(key=lambda q:(q[0].degree(),tuple(map(int,q[0].coeffs()))))
    need(raw==R and 1<=len(rows)<=76 and sum(f.degree()*e for f,e in rows)==76,
         "whole degree-76 factorization multiply-back")
    distinct=Z([1])
    for g,_ in rows:
        need(distinct.gcd(g).degree()==0,"mutually disjoint exact scale factors")
        distinct=distinct*g
    comp=[]; budget=[WIRE_BUDGET]; prod_count=[0]; real_count=[0]
    for idx,(F,m) in enumerate(rows):
        z={"t_factor_hex":wire(F).decode("ascii"),"multiplicity":m,"t_degree":F.degree()}
        K=Field(fl,F,prod_count)
        try:
            a=K.lift(p2[3])
            need(bool(a),"actual alpha remains nonzero by prior support gcd")
            g,rad=receiver(K,monic,E)
            z["r_gcd_degree_counting_multiplicity"]=len(g)-1
            z["r_gcd_radical_degree"]=len(rad)-1
            if len(rad)!=2:
                z["status"]="OPEN: nonlinear same-r receiver support"
                wire_field(z,"u_squarefree_support",rad,budget)
            else:
                u=-rad[0]
                r=K.mul(u,K.inv(a))
                reads=field_tables(K,tab,r)
                need(not reads["P2"][0] and not reads["E"][0],"direct original same-r clock checks")
                st,disc,Y=old_and_tenth(K,reads,r,z)
                z["status"]=st
                if disc is not None:
                    wire_field(z,"r_and_Y_linear",[r,Y],budget)
                    try:
                        q,c=signs(K,disc[0],disc[1],real_count)
                        z["exact_sign_queries"]=q
                        z["old_real_sign_counts"]=c
                        z["status"]="NECESSARY REAL SUPPORT ONLY" if c["++"] else "EXCLUDED by strict old real discriminants"
                    except Limit as err:
                        z["status"]="OPEN: linear same-r and tenth cuts passed; reality unclassified"
                        z["real_open_reason"]=str(err)
        except Limit as err:
            z["status"]="OPEN: exact field budget"
            z["open_reason"]=str(err)
        comp.append(z)
        log("factor "+str(idx+1)+"/"+str(len(rows))+": degree "+str(F.degree())+"; "+z["status"])
    kept=[j for j,z in enumerate(comp) if not z["status"].startswith("EXCLUDED")]
    open_=[j for j,z in enumerate(comp) if z["status"].startswith("OPEN")]
    real=[j for j,z in enumerate(comp) if z["status"]=="NECESSARY REAL SUPPORT ONLY"]
    tested=[j for j,z in enumerate(comp) if "original_tenth_square_reads_zero" in z]
    need(sorted(open_+real)==kept,"every retained factor classified as OPEN or necessary real")
    return {"factors":comp,"exact_scale_factor_count":len(comp),
            "kept_factors_zero_based":kept,"open_factors_zero_based":open_,
            "necessary_real_factors_zero_based":real,"two_square_tested_factors_zero_based":tested,
            "remaining_degree_counting_input_multiplicity":sum(comp[j]["t_degree"]*comp[j]["multiplicity"] for j in kept),
            "remaining_distinct_scale_degree":sum(comp[j]["t_degree"] for j in kept),
            "field_products":prod_count[0],"real_signed_steps":real_count[0]}


def run(fl,old,head,eread,O):
    k=kernel(old,head,eread)
    U=k["data"](fl)
    R=parent(U["Z"],O)
    E=k["e_shape"](k,U)
    cu=k["Cubic"](U["Z"],U["p2"])
    Z=U["Z"]
    x=Z([0,1])
    b=528*x**4-528*x**3+180*x*x-24*x+1
    pure=x*k["d5"](x)*k["d5"](2*x)*b
    need(R.gcd(cu.alpha).degree()==R.gcd(pure).degree()==0,
         "inherited exact leader and four paid pure scales disjoint")
    ar=k["rcoeff"](U["Z"],E,16,61)
    rep=cu.reduce_hom(ar+(cu.zero,)*(17-len(ar)),cu.powers(16))
    need([zmeta(p) for p in rep]==O["E_u_remainders"],"all three observed E coefficients match")
    tab=tables(k,U,E)
    out=factor_rows(fl,R,U["p2"],cu.cb+(cu.one,),rep,tab)
    if not out["kept_factors_zero_based"]:
        out["status"]="EMPTY: stated physical repeat"
    elif not out["necessary_real_factors_zero_based"]:
        out["status"]="OPEN: no classified real receiver survives, some fibres unclassified"
    elif out["open_factors_zero_based"]:
        out["status"]="NECESSARY REAL SUPPORT with additional OPEN fibres"
    else:
        out["status"]="NECESSARY REAL SUPPORT ONLY"
    out["exact_scope"]=SCOPE+"; X11=X10 only"
    out["not_tested"]=O["untouched"]
    out["preprocessing_products"]=cu.products
    return out


def timeout(_a,_b):
    raise TimeoutError("one fixed phase; no verified complete receipt")


def main():
    need(len(sys.argv)==1 and __debug__,"fixed degree-76 same-r gate")
    setrlimit(RLIMIT_CPU,(47,51))
    setrlimit(RLIMIT_AS,(768*2**20,768*2**20))
    signal(SIGALRM,timeout)
    alarm(55)
    old,head,eread,O=auth()
    import flint
    need(flint.__version__=="0.9.0","fixed exact FLINT interface")
    log("all parents authenticated")
    out=dumps(run(flint,old,head,eread,O),separators=(",",":"),sort_keys=True)
    need(len(out.encode("utf-8"))+1<=OUT,"complete bounded receipt")
    print(out,flush=True)
    alarm(0)


if __name__=="__main__":
    main()
