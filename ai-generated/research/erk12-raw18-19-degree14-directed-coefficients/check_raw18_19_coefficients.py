#!/usr/bin/env python3
"""Held directed coefficient construction for raw18/19, no root isolation."""
import argparse
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import re

BASE="ai-generated/research/"
FIXED="erk12-size6-release-fixed-fold/receipt.json"
HANKEL="erk12-size6-release-unary-first-level-hankel/receipt.json"
ARC="erk12-raw18-19-three-point-projective-screen/receipt.json"
DEGREE_PROOF="63d7564e142be30c3d1b50c240105f413e3a599b4ce957ecfe2a06a1ad1595aa"
DEGREE_PATH="erk12-raw18-19-symmetric-degree14-projective-reduction/README.md"
PIN={
    DEGREE_PATH:DEGREE_PROOF,
    FIXED:"d60acd30aa1b74824dc347da7148cef2eb1e9ba713874ff9c87bfd6f6e09eeb6",
    HANKEL:"29f68fbfa54123fe16e9ac29326161de456c21366cfa160b8ba6c3fbf56d1965",
    ARC:"2d69c72bd7fa19bd28778d57571d37052cf8a8ef680d9394ccee31c055d423f4",
    "erk12-two-moved-clocks-quadrature-screen/README.md":"214235f4eb501bf46f97aa761a6c3c6ac10d380f7ae1883c27c69c8f83445885",
    "erk12-fixed-clock-stacked-size6-release-veto/README.md":"cbdce5352af18fec60d5ef28e0ce7d6832516d8ec35c58a59e2efc3e4b6ca209",
    "erk12-size6-release-unary-first-level-hankel/README.md":"50f635086f1dd774b6cfaf058d0a1209071181fd4fa6e683e5857ec153e271ed",
    "erk12-f9-offmesh-interleaved-repeat-twelve/README.md":"cd3eb15c1a0657a4d1cdbaf9604eb973f8a9a3d0416ccf83a27791e36721c9b3",
    "erk12-f9-offmesh-interleaved-repeat-twelve/physical.py":"5d5c30c2ae8337e0c6de56d09ca495fb4548d75d2157cffb8b57ba8143f6367e",
}
PREC=768
S=1<<PREC
REPS=(10,11,12,13,14,15,16,18,19)
SIX=(10,11,12,13,14,15)
SEVEN=SIX+(0,)  # tag 0 is the unweighted contact rho, not the origin
D,E,STAR=18,19,16
CAP={"input_bytes_each":65536,"receipt_bytes":65536,"ops":60000,"divisions":512,
     "register_bits":4096,"q_terms":6,"h_terms":35,"external_wall_seconds":30,
     "external_memory_mib":256}
CT={x:0 for x in ("add","sub","scale","mul","div","meet","read","zero_consistency")}
NOPS=0
MAXBITS=PREC+1
HEX=re.compile(r"-?0x[0-9a-f]+\Z")

def need(ok,label):
    if not ok:
        raise ArithmeticError(label)

def op(k):
    global NOPS
    NOPS+=1
    CT[k]+=1
    need(NOPS<=CAP["ops"] and CT["div"]<=CAP["divisions"],"bounded dyadic operation cap")

def wide(*xx):
    global MAXBITS
    MAXBITS=max(MAXBITS,*(abs(x).bit_length() for x in xx))
    need(MAXBITS<=CAP["register_bits"],"bounded integer register cap")

class I:
    __slots__=("lo","hi")
    def __init__(self,lo,hi):
        need(lo<=hi,"exact enclosures disjoint")
        wide(lo,hi)
        self.lo,self.hi=lo,hi
    def __add__(self,b):
        op("add")
        return I(self.lo+b.lo,self.hi+b.hi)
    def __sub__(self,b):
        op("sub")
        return I(self.lo-b.hi,self.hi-b.lo)
    def by(self,n):
        op("scale")
        x,y=self.lo*n,self.hi*n
        return I(min(x,y),max(x,y))
    def __mul__(self,b):
        op("mul")
        x=[i*j for i in (self.lo,self.hi) for j in (b.lo,b.hi)]
        wide(*x)
        return I(min(x)//S,-((-max(x))//S))
    def __truediv__(self,b):
        need(b.sign()!=0,"unseparated dyadic divisor")
        op("div")
        x=[i*S for i in (self.lo,self.hi)]
        wide(*x)
        y=(b.lo,b.hi)
        return I(min(a//d for a in x for d in y),max(-((-a)//d) for a in x for d in y))
    def meet(self,b):
        op("meet")
        return I(max(self.lo,b.lo),min(self.hi,b.hi))
    def zero(self):
        return self.lo==self.hi==0
    def sign(self):
        return int(self.lo>0)-int(self.hi<0)
    def enc(self):
        return [hex(self.lo),hex(self.hi)]

Z,O,A0,RHO=I(0,0),I(S,S),I(S//4,S//4),I(S//2,S//2)

def unit(x,label):
    need(x.sign()!=0,"archived/input guard unseparated: "+label)
    return x

def zero_consistent(x,label):
    op("zero_consistency")
    need(x.lo<=0<=x.hi,"algebraically zero slot has inconsistent interval: "+label)
    return x.enc()

def read(x):
    need(isinstance(x,list) and len(x)==2 and all(isinstance(y,str) and len(y)<=260
         and HEX.fullmatch(y) for y in x),"archived dyadic endpoint shape")
    op("read")
    return I(*(int(y,16) for y in x))

def total(xs):
    a=Z
    for x in xs:
        a=a+x
    return a

def prod(xs):
    a=O
    for x in xs:
        a=a*x
    return a

def auth(path,digest):
    with path.open("rb") as f:
        b=f.read(CAP["input_bytes_each"]+1)
    need(0<len(b)<=CAP["input_bytes_each"] and sha256(b).hexdigest()==digest,
         "wrong source bytes: "+str(path))
    return b

def ingress(repo):
    src={}
    for path,h in PIN.items():
        b=auth(repo/BASE/path,h)
        if path in (FIXED,HANKEL,ARC):
            src[path]=json.loads(b)
    r,h,a=src[FIXED],src[HANKEL],src[ARC]
    pg=r["projective_gate"]
    need(r["endpoint_format"]=="hex endpoints, scaled by 2^-768" and r["repeated_group"]==STAR
         and pg["chart_f"]==[1,0] and pg["chart_e"]==[0,1]
         and pg["status"]=="NO_NONZERO_RELEASE" and len(pg["branches"])==2
         and all(x["delta_square_status"]=="NEGATIVE" for x in pg["branches"]),"old exact Q scope")
    groups=r["scalar_groups"]
    need(tuple(x["rep"] for x in groups)==REPS,"fixed original physical suffix groups")
    need(h["endpoint_scale"]=="2^-768" and len(h["result_by_ray"])==2,"old exact H scope")
    ray=[]
    for v,x in zip(pg["branches"],h["result_by_ray"],strict=True):
        need(x["status"]=="EXCLUDED_BY_UNARY_FIRST_LEVEL"
             and v["u_enclosure"]==x["ray_u"],"old exact H branch correspondence")
        u,det=read(x["ray_u"]),read(x["determinant"])
        need(det.lo>0,"old positive Hankel determinant")
        ray.append((u,det))
    need(ray[0][0].hi<ray[1][0].lo or ray[1][0].hi<ray[0][0].lo,"old distinct projective roots")
    need(a["endpoint_scale"]=="2^-768" and a["status"]=="NO_CERTIFIED_SIGN_BRACKET"
         and a["points_checked"]==3 and a["cells_checked"]==0
         and len(a["points"])==3 and all(x["resultant_sign"]==-1 for x in a["points"]),
         "prior exact arc receipt provenance")
    geo=a["geometry"]
    c={x["rep"]:read(x["clock"]) for x in groups}
    w={x["rep"]:unit(read(x["weight"]),f"old mass {x['rep']}") for x in groups}
    om={x["rep"]:read(x["nodal_derivative"]) for x in groups}
    c[13]=c[13].meet(O)  # exact pinned raw13/20 physical clock
    c[D]=c[D].meet(read(geo["d"]))
    c[E]=c[E].meet(read(geo["e"]))
    need(w[STAR].lo>0,"old positive repeat mass")
    wmid=unit((RHO-total(w[z]*c[z] for z in REPS))/A0,"old midpoint mass")
    wzero=unit(O-total(w[z] for z in REPS)-wmid,"old origin mass")
    for z in REPS:
        factors=[unit(c[z]-c[j],f"original labels {z}/{j}") for j in REPS if j!=z]
        om[z]=unit(om[z].meet(prod(factors)),f"Omega' at {z}")
        unit(c[z]*(c[z]-A0)*(c[z]-RHO),f"old decoder contact guard {z}")
    g={z:w[z]*c[z]*(c[z]-A0)*om[z] for z in REPS}
    g[D]=g[D].meet(read(geo["A_d"]))
    g[E]=g[E].meet(read(geo["A_e"]))
    ad,ae=unit(g[D],"A"),unit(g[E],"B")
    ab=unit(ad*ae,"mover numerator product AB")
    d,e=c[D],c[E]
    de=unit(d-e,"old movers distinct")
    cc=((ad-ae)/de).meet(read(geo["A_de"]))
    vv=(ad+e*cc).meet(ae+d*cc)
    x={**{z:c[z] for z in SIX},0:RHO}
    omf={z:unit(prod(unit(x[z]-x[j],f"F nodes {z}/{j}") for j in SEVEN if j!=z),f"F' at {z}") for z in SEVEN}
    beta={}
    g0={}
    aux={}
    for z in SIX:
        dz,ez=unit(x[z]-d,f"fixed {z} versus raw18"),unit(x[z]-e,f"fixed {z} versus raw19")
        g0[z]=unit(g[z],f"f_{z}(0)")
        j1=((g0[z]-ad)/dz-(g0[z]-ae)/ez)/de
        # Independently integrate P/(X-z) on the old support, reading only z,d,e:
        j2=g0[z]/(dz*ez)+ad/(de*dz.by(-1))+ae/(de*ez)
        jz=j1.meet(j2)
        slope=cc*cc+(cc*x[z]-vv)*jz
        beta[z]=slope/g0[z]
        aux[z]={"J":jz.enc(),"slope":slope.enc()}
    g0[0]=unit((RHO-d)*(RHO-e),"f_rho(0)")
    beta[0]=(cc*RHO-vv)/g0[0]
    aux[0]={"slope":(cc*RHO-vv).enc()}
    invf={z:O/omf[z] for z in SEVEN}
    check=[Z]*7
    for z in SEVEN:
        u=invf[z]
        for k in range(7):
            check[k]=check[k]+u
            if k<6:
                u=u*x[z]
    bzero=[zero_consistent(check[k],f"monic F barycentric moment {k}") for k in range(6)]
    btop=check[6].meet(O).enc()
    q0=[read(v) for v in pg["chart_q"]]
    need(len(q0)==3 and q0[2].sign()!=0,"old affine projective chart leading guard")
    q0[1]=q0[1].by(2)
    guard={"physical_group_order":REPS,"old_pooled_mass_signs":{z:w[z].sign() for z in REPS},
           "old_contact_weight_signs":[wzero.sign(),wmid.sign()],"A":ad.enc(),"B":ae.enc(),
           "C":cc.enc(),"V":vv.enc(),"AB":ab.enc(),"normalized_common_linear_factors":{
             z:{"node":x[z].enc(),"unnormalized_f0":g0[z].enc(),"beta":beta[z].enc(),
                "Fprime":omf[z].enc(),**aux[z]} for z in SEVEN},
           "complete_barycentric_consistency_zero_boxes":bzero,"monic_top_consistency":btop}
    return x,invf,beta,ab,q0,ray,guard

def pmul(a,b):
    out=[Z]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        if u.zero():
            continue
        for j,v in enumerate(b):
            if not v.zero():
                out[i+j]=out[i+j]+u*v
    return out

def pprod(ps):
    out=[O]
    for p in ps:
        out=pmul(out,p)
    return out

def psum(a,b,sgn):
    n=max(len(a),len(b))
    ans=[]
    for i in range(n):
        x=a[i] if i<len(a) else Z
        y=b[i] if i<len(b) else Z
        ans.append(x+y if sgn==1 else x-y)
    return ans

def zeros_poly(a):
    return all(x.zero() for x in a)

def add_term(out,t,x):
    need(len(out)==len(t) and len(out[0])==len(x),"full fixed coefficient shape")
    for i,v in enumerate(t):
        for j,u in enumerate(x):
            out[i][j]=out[i][j]+v*u

def cons_row(a,label):
    return [zero_consistent(x,f"{label}/p{k}") for k,x in enumerate(a)]

def assemble(x,invf,beta):
    f={z:[O,beta[z]] for z in SEVEN}
    qw,qu=([[Z]*3 for _ in range(6)] for _ in range(2))
    hw,hu=([[Z]*4 for _ in range(5)] for _ in range(2))
    qterms,hterms=0,0
    for z in SIX:
        qterms+=1
        k=x[z]*(x[z]-A0)*(x[z]-RHO)
        atom=[a*(k*invf[z]) for a in pmul([O,x[z]],[O,x[z]])]
        t=pprod(f[u] for u in SIX if u!=z)
        add_term(qu,t,atom)
        add_term(qw,t,[beta[z]*a for a in atom])
    for J in combinations(SEVEN,3):
        hterms+=1
        vand=prod(x[v]-x[u] for u,v in combinations(J,2))
        c=(vand*vand)*prod(invf[z] for z in J)
        atom=[c*a for a in pprod([O,x[z]] for z in J)]
        t=pprod(f[z] for z in SEVEN if z not in J)
        add_term(hu,t,atom)
        b=prod(beta[z] for z in J)
        add_term(hw,t,[b*a for a in atom])
    need(qterms==CAP["q_terms"] and hterms==CAP["h_terms"],"six/35 exact term coverage")
    # This does NOT infer algebraic zero from a zero-containing interval.
    # The pinned degree proof and the complete barycentric sums give exactly:
    # beta/(1+beta*t) = (1 - 1/(1+beta*t))/t;
    # qu = -t*qw, hu = -t^3*hw with the SAME normalized indexed products.
    # Cauchy--Binet accounts for the cubic determinant sign.
    # The full rows were constructed above; both exact zero and kept rows now
    # get an outward-consistency pass before the analytically licensed drop.
    checks={"Q_weighted_t5":cons_row(qw[5],"Q weighted high"),
            "Q_unweighted_t0":cons_row(qu[0],"Q unweighted low"),
            "H_weighted_t2_through4":[cons_row(hw[k],f"H weighted t{k}") for k in range(2,5)],
            "H_unweighted_t0_through2":[cons_row(hu[k],f"H unweighted t{k}") for k in range(3)]}
    q=[[v.meet(u.by(-1)) for v,u in zip(qw[k],qu[k+1],strict=True)] for k in range(5)]
    h=[[v.meet(u.by(-1)) for v,u in zip(hw[k],hu[k+3],strict=True)] for k in range(2)]
    return q,h,checks,{"Q":qterms,"H":hterms}

def horner(p,x):
    v=Z
    for a in reversed(p):
        v=v*x+a
    return v

def anchor(q,h,ab,q0,ray):
    q[0]=[v.meet(ab*u) for v,u in zip(q[0],q0,strict=True)]
    ab3=ab*ab*ab
    roots=[horner(h[0],u).meet(ab3*det) for u,det in ray]
    lead=unit(q[0][2],"normalized old Q leading coefficient")
    # In the codomain basis Q, uQ, u^2 Q, 1, u, the last block is
    # multiplication by H mod Q. Basis determinant is +q2^3.
    value=unit(lead*lead*lead*roots[0]*roots[1],"old resultant value via both true roots")
    return value,[v.enc() for v in roots]

def matrix(q,h):
    qt=[list(v) for v in zip(*q,strict=True)]
    ht=[list(v) for v in zip(*h,strict=True)]
    cols=[(qt,j) for j in range(3)]+[(ht,j) for j in range(2)]
    return [[p[i-j] if 0<=i-j<len(p) else [Z] for p,j in cols] for i in range(5)]

def resultant(q,h):
    mat=matrix(q,h)
    @lru_cache(None)
    def laplace(i,cols):
        if not cols:
            return [O]
        out=[Z]
        for k,j in enumerate(cols):
            # Laplace on the transpose: fixed input column, available output rows.
            if not zeros_poly(mat[j][i]):
                term=pmul(mat[j][i],laplace(i+1,cols[:k]+cols[k+1:]))
                out=psum(out,term,-1 if k%2 else 1)
        return out
    a=laplace(0,tuple(range(5)))
    d={0:[O]}
    for i in range(5):
        nxt={}
        for mask,p in d.items():
            for j in range(5):
                if mask&(1<<j) or zeros_poly(mat[i][j]):
                    continue
                k=mask|(1<<j)
                sgn=-1 if (mask>>(j+1)).bit_count()%2 else 1
                nxt[k]=psum(nxt.get(k,[Z]),pmul(p,mat[i][j]),sgn)
        d=nxt
    b=d.get(31,[Z])
    need(len(a)<=15 and len(b)<=15,"resultant structural degree fourteen")
    return [x.meet(y) for x,y in zip(a+[Z]*(15-len(a)),b+[Z]*(15-len(b)),strict=True)]

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--repo",type=Path,required=True)
    a=p.parse_args()
    x,invf,beta,ab,oldq,ray,guard=ingress(a.repo)
    q,h,checks,terms=assemble(x,invf,beta)
    old,anchor_h=anchor(q,h,ab,oldq,ray)
    r=resultant(q,h)
    r[0]=r[0].meet(old)
    need(r[0].sign()!=0,"old nonidentity anchor")
    receipt={"status":"COEFFICIENT_ENCLOSURES_ONLY","scope":"raw18/19 first-size-six projected rank only",
             "not_claimed":"no root isolation, exclusion, support fit, or tableau",
             "endpoint_scale":"2^-768","inputs":PIN,"degree_proof_sha256":DEGREE_PROOF,
             "checker_sha256":sha256(Path(__file__).read_bytes()).hexdigest(),
             "encoding":"t-major, binary p0^(degree-i)*p1^i; the mixed coefficient is literal",
             "Q_t0_through_t4":[[v.enc() for v in row] for row in q],
             "H_t0_through_t1":[[v.enc() for v in row] for row in h],
             "resultant_t0_through_t14":[v.enc() for v in r],
             "resultant_separated_coefficient_indices":[i for i,v in enumerate(r) if v.sign()!=0],
             "resultant_t0_independent_anchor":old.enc(),"old_branch_H_anchors":anchor_h,
             "structural_zero_enclosures_are_consistency_only":checks,
             "normalized_ingress":guard,"terms":terms,"caps":CAP,"counts":CT,
             "total_ops":NOPS,"maximum_integer_bits":MAXBITS}
    raw=json.dumps(receipt,sort_keys=True,separators=(",",":"))
    need(len(raw)<=CAP["receipt_bytes"],"receipt byte cap")
    print(raw)

if __name__=="__main__":
    main()
