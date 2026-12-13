#!/usr/bin/env python3
"""Held sign of the original S0 square read at the one accepted raw18/19 bracket."""
import argparse
from hashlib import sha256
from itertools import permutations
import json
from math import gcd
from pathlib import Path
import re

BASE="ai-generated/research/"
OLD="erk12-size6-release-fixed-fold/receipt.json"
COEFF="erk12-raw18-19-degree14-directed-coefficients/receipt.json"
COVER="erk12-raw18-19-positive-bernstein-cover/receipt.json"
SUPPORT="erk12-raw18-19-first-bracket-support-real-factor/README.md"
PIN={
    OLD:"d60acd30aa1b74824dc347da7148cef2eb1e9ba713874ff9c87bfd6f6e09eeb6",
    COEFF:"014127340b962fb20f61f30cb25fddcb879fcc58b8277fe28e91ec1e16674ba3",
    COVER:"35cc54a97192e3e448874e32b1cd1472d4eb8436b8fd69ed1af301f04c3ccd4d",
    SUPPORT:"3cc2744a48801cb55eb4064a06617d67dee357cd767a613690a4bb69b913c270",
    "erk12-raw18-19-symmetric-degree14-projective-reduction/README.md":"63d7564e142be30c3d1b50c240105f413e3a599b4ce957ecfe2a06a1ad1595aa",
    "erk12-raw18-19-degree14-directed-coefficients/README.md":"0e13a1b47928a254b953ae12dd3d9988996ccaaf827ed829027286d307b9dcbd",
}
PREC=768
S=1<<PREC
QD=1<<44
SIX=(10,11,12,13,14,15)
STAR,D,E=16,18,19
SEVEN=SIX+(STAR,)
REPS=SEVEN+(D,E)
CAP={"input_bytes_each":65536,"receipt_bytes":65536,"bisections":32,
     "cofactors":20,"adjugate_rows":5,"dyadic_operations":8000,
     "register_bits":4096,"external_wall_seconds":30,"external_memory_mib":128}
CT={k:0 for k in ("read","add","sub","mul","scale","divide","bitest","meet")}
OPS=0
BITS=PREC+1
NBISECT=0
NCOFACTOR=0
HEX=re.compile(r"-?0x[0-9a-f]+\Z")

class Guard(Exception):
    pass

def need(ok,label):
    if not ok:
        raise ArithmeticError(label)

def guard(ok,label):
    if not ok:
        raise Guard(label)

def step(k):
    global OPS
    OPS+=1
    CT[k]+=1
    need(OPS<=CAP["dyadic_operations"],"bounded dyadic operation cap")

def wide(*xs):
    global BITS
    BITS=max(BITS,*(abs(x).bit_length() for x in xs))
    need(BITS<=CAP["register_bits"],"bounded integer register cap")

class I:
    __slots__=("lo","hi")
    def __init__(self,lo,hi):
        need(lo<=hi,"inconsistent outward intervals")
        wide(lo,hi)
        self.lo,self.hi=lo,hi
    def __add__(self,y):
        step("add")
        return I(self.lo+y.lo,self.hi+y.hi)
    def __sub__(self,y):
        step("sub")
        return I(self.lo-y.hi,self.hi-y.lo)
    def by(self,n):
        step("scale")
        a,b=self.lo*n,self.hi*n
        return I(min(a,b),max(a,b))
    def __mul__(self,y):
        step("mul")
        p=[a*b for a in (self.lo,self.hi) for b in (y.lo,y.hi)]
        wide(*p)
        return I(min(p)//S,-((-max(p))//S))
    def sq(self):
        step("mul")
        a,b=self.lo*self.lo,self.hi*self.hi
        wide(a,b)
        return I((0 if self.lo<=0<=self.hi else min(a,b))//S,-((-max(a,b))//S))
    def __truediv__(self,y):
        step("divide")
        need(y.sign()!=0,"unguarded interval division")
        p=[a*S for a in (self.lo,self.hi)]
        wide(*p)
        d=(y.lo,y.hi)
        return I(min(n//b for n in p for b in d),max(-((-n)//b) for n in p for b in d))
    def meet(self,y):
        step("meet")
        return I(max(self.lo,y.lo),min(self.hi,y.hi))
    def sign(self):
        return int(self.lo>0)-int(self.hi<0)
    def zero(self):
        return self.lo==self.hi==0
    def enc(self):
        return [hex(self.lo),hex(self.hi)]

Z,O,A0,RHO=I(0,0),I(S,S),I(S//4,S//4),I(S//2,S//2)

def unit(x,label):
    guard(x.sign()!=0,label+": divisor sign unseparated")
    return x

def pos(x,label):
    guard(x.lo>0,label+": positivity unseparated")
    return x

def read(v):
    need(isinstance(v,list) and len(v)==2 and all(isinstance(x,str) and len(x)<=1027
         and HEX.fullmatch(x) for x in v),"exact archived interval shape")
    step("read")
    return I(*(int(x,16) for x in v))

def isum(xs):
    a=Z
    for x in xs:
        a=a+x
    return a

def iprod(xs):
    a=O
    for x in xs:
        a=a*x
    return a

def rat(n,d):
    need(n>0 and d>0,"finite positive bracket endpoint")
    g=gcd(n,d)
    return [n//g,d//g]

def payload(repo):
    db={}
    for k,h in PIN.items():
        with (repo/BASE/k).open("rb") as f:
            b=f.read(CAP["input_bytes_each"]+1)
        need(0<len(b)<=CAP["input_bytes_each"] and sha256(b).hexdigest()==h,"pinned source bytes: "+k)
        if k in (OLD,COEFF,COVER):
            db[k]=json.loads(b)
    old,co,cv=db[OLD],db[COEFF],db[COVER]
    need(old["endpoint_format"]=="hex endpoints, scaled by 2^-768"
         and old["repeated_group"]==STAR,"fixed-group exact source shape")
    need(co["status"]=="COEFFICIENT_ENCLOSURES_ONLY" and co["endpoint_scale"]=="2^-768"
         and co["encoding"]=="t-major, binary p0^(degree-i)*p1^i; the mixed coefficient is literal"
         and co["degree_proof_sha256"]==PIN["erk12-raw18-19-symmetric-degree14-projective-reduction/README.md"],
         "archived coefficient normalization")
    need(cv["closed_dyadic_cover_verified_nonroot_boundaries"] and len(cv["accepted_finite_simple_brackets"])==1,
         "one archived simple bracket")
    br=cv["accepted_finite_simple_brackets"][0]
    need(br["status"]=="ONE_SIMPLE_PROJECTED_ROOT_FINITE_POSITIVE_BRACKET"
         and br["root_multiplicity_lower"]==br["root_multiplicity_upper"]==1
         and br["t_endpoints"]==[[2047,1],[4095,1]]
         and br["u_endpoints"]==[[2047,2048],[4095,4096]]
         and br["strict_T_endpoint_signs"]==[-1,1],"exact accepted first bracket only")
    r=[read(x) for x in co["resultant_t0_through_t14"]]
    q=[[read(x) for x in row] for row in co["Q_t0_through_t4"]]
    h=[[read(x) for x in row] for row in co["H_t0_through_t1"]]
    need(len(r)==15 and len(q)==5 and len(h)==2 and all(len(x)==3 for x in q)
         and all(len(x)==4 for x in h),"accepted R,Q#,H# coefficient widths")
    return old,co["normalized_ingress"],br,r,q,h

def square_ingress(old,data):
    groups=old["scalar_groups"]
    need(tuple(x["rep"] for x in groups)==REPS,"actual nine old suffix groups")
    c={x["rep"]:read(x["clock"]) for x in groups}
    w={x["rep"]:read(x["weight"]) for x in groups}
    om={x["rep"]:read(x["nodal_derivative"]) for x in groups}
    pos(w[STAR],"original repeated mass")
    ff=data["normalized_common_linear_factors"]
    beta={}
    for z in SIX:
        c[z]=c[z].meet(read(ff[str(z)]["node"]))
        beta[z]=read(ff[str(z)]["beta"])
    d,e,x=c[D],c[E],c[STAR]
    de=unit(d-e,"old moving separation")
    xd,xe=unit(x-d,"repeat/old d separation"),unit(x-e,"repeat/old e separation")
    ag=(w[D]*d*(d-A0)*om[D]).meet(read(data["A"]))
    bg=(w[E]*e*(e-A0)*om[E]).meet(read(data["B"]))
    ab=pos((ag*bg).meet(read(data["AB"])),"moving numerator product")
    cc=((ag-bg)/de).meet(read(data["C"]))
    vv=(ag+e*cc).meet(bg+d*cc).meet(read(data["V"]))
    g=unit(w[STAR]*x*(x-A0)*om[STAR],"repeat g(0)")
    j1=((g-ag)/xd-(g-bg)/xe)/de
    j2=g/unit(xd*xe,"repeat/old movers product")+ag/(de*xd.by(-1))+bg/(de*xe)
    j=j1.meet(j2)
    fprime=cc*cc+(cc*x-vv)*j
    drift=(ab+(cc*x-vv)*g)/unit(xd*xe,"repeat L0")
    fprime=fprime.meet(drift)
    beta[STAR]=fprime/g
    der={z:unit(iprod(c[z]-c[j] for j in SEVEN if j!=z),f"F0 prime at fixed group {z}")
         for z in SEVEN}
    for z in SIX:
        d1=read(ff[str(z)]["Fprime"])*(c[z]-x)/unit(c[z]-RHO,f"site {z}/rho separation")
        der[z]=unit(der[z].meet(d1),f"two reads of F0 prime {z}")
    k={z:c[z]*(c[z]-A0)/der[z] for z in SEVEN}
    ev={"AB":ab.enc(),"repeat_beta":beta[STAR].enc(),"repeat_J":j.enc(),
        "repeat_numerator_slope":fprime.enc(),"fixed_groups_for_S0":SEVEN}
    return c,beta,k,ab,ev

def evalv(r,n):
    need(0<n<QD,"strict reciprocal chart")
    a,b=0,0
    for j,u in enumerate(r):
        step("bitest")
        m=(QD-n)**j*n**(14-j)
        lo,hi=m*u.lo,m*u.hi
        a,b=a+lo,b+hi
        wide(m,lo,hi,a,b)
    den=QD**14
    wide(den)
    return I(a//den,-((-b)//den))

def first_bracket(r,br):
    global NBISECT
    lo,hi=QD//4096,QD//2048
    yl=evalv(r,lo).meet(read(br["T_endpoint_enclosures"][1]))
    yh=evalv(r,hi).meet(read(br["T_endpoint_enclosures"][0]))
    need(yl.sign()==1 and yh.sign()==-1,"reversed-v endpoint sign guard")
    stopped=False
    for _ in range(CAP["bisections"]):
        wide(lo+hi)
        need((lo+hi)%2==0 and hi-lo>=2,"exact fixed-width dyadic bisection")
        mid=(lo+hi)//2
        y=evalv(r,mid)
        NBISECT+=1
        if y.sign()==0:
            stopped=True
            break
        if y.sign()==yl.sign():
            lo,yl=mid,y
        else:
            need(y.sign()==yh.sign(),"preserve strict opposite signs")
            hi,yh=mid,y
    need(0<lo<hi<QD and QD%4096==0 and S%QD==0,"strict finite reciprocal bracket")
    v=I(lo*(S//QD),hi*(S//QD))
    return v,{"reciprocal_v_endpoints":[rat(lo,QD),rat(hi,QD)],
              "positive_t_endpoints":[rat(QD-hi,hi),rat(QD-lo,lo)],
              "strict_v_endpoint_signs":[yl.sign(),yh.sign()],
              "T_v_endpoint_enclosures":[yl.enc(),yh.enc()],
              "bisections":NBISECT,"stopped_on_unseparated_midpoint":stopped}

def powers(x,n):
    p=[O]
    for _ in range(n):
        p.append(p[-1]*x)
    return p

def scaled_forms(rows,v):
    n=len(rows)-1
    vp,wp=powers(v,n),powers(O-v,n)
    g=[vp[n-i]*wp[i] for i in range(n+1)]
    return [isum(g[i]*rows[i][j] for i in range(n+1)) for j in range(len(rows[0]))]

def matrix(q,h):
    cols=[(q,j) for j in range(3)]+[(h,j) for j in range(2)]
    return [[p[i-j] if 0<=i-j<len(p) else Z for p,j in cols] for i in range(5)]

def cofactor(m,out_row,in_col):
    global NCOFACTOR
    NCOFACTOR+=1
    need(NCOFACTOR<=CAP["cofactors"],"bounded adjugate cofactors")
    a=[[m[i][j] for j in range(5) if j!=in_col] for i in range(5) if i!=out_row]
    c=Z
    for p in permutations(range(4)):
        w=[a[i][j] for i,j in enumerate(p)]
        if any(x.zero() for x in w):
            continue
        term=iprod(w)
        k=out_row+in_col+sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))
        c=c-term if k%2 else c+term
    return c

def eval_binary(z,p0,p1):
    n=len(z)-1
    a,b=powers(p0,n),powers(p1,n)
    return isum(c*a[n-i]*b[i] for i,c in enumerate(z))

def projective(q,h):
    m=matrix(q,h)
    chart={}
    evidence={}
    for j in range(CAP["adjugate_rows"]):
        row={i:cofactor(m,i,j) for i in (0,1,3,4)}
        for name,n,d in (("p0=1",1,0),("p1=1",3,4)):
            if row[d].sign()==0:
                continue
            r=row[n]/row[d]
            chart[name]=chart[name].meet(r) if name in chart else r
            evidence.setdefault(name,[]).append({"input_column":j,
                "adjugate_row_numerator":row[n].enc(),"adjugate_row_denominator":row[d].enc()})
    need(NCOFACTOR==20,"fixed 5 by 4 cofactor scope")
    forms_rule_out_infinity=q[-1].sign()!=0 or h[-1].sign()!=0
    for name,x in chart.items():
        p0,p1=(O,x) if name=="p0=1" else (x,O)
        a,b=eval_binary(q,p0,p1),eval_binary(h,p0,p1)
        need(a.lo<=0<=a.hi and b.lo<=0<=b.hi,"adjugate ratio inconsistent with common point")
    return chart,evidence,forms_rule_out_infinity

def square_read(chart,v,ingress):
    c,beta,k,ab,_=ingress
    terms={}
    for z in SEVEN:
        den=pos(v+beta[z]*(O-v),f"normalized live fixed-pole factor {z}")
        terms[z]=(k[z]*beta[z])/den
    moment_atoms={z:(O,c[z],c[z].sq()) for z in SEVEN}
    moments=[isum(terms[z]*moment_atoms[z][i] for z in SEVEN) for i in range(3)]
    out={}
    for name,x in chart.items():
        p0,p1=(O,x) if name=="p0=1" else (x,O)
        direct=isum(terms[z]*(p0+p1*c[z]).sq() for z in SEVEN)
        bank=eval_binary([moments[0],moments[1].by(2),moments[2]],p0,p1)
        s=direct.meet(bank)
        val=s*(v/ab)
        out[name]=val
    return out

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--repo",required=True,type=Path)
    a=p.parse_args()
    old,ing,br,r,q,h=payload(a.repo)
    v,bounds=first_bracket(r,br)
    qr,hr=scaled_forms(q,v),scaled_forms(h,v)
    project,evidence,finite_by_forms=projective(qr,hr)
    receipt={"scope":"one accepted first bracket, nonzero size-six release, positive repeat half-split",
             "not_claimed":"no full-tail isolation, no tableau, no other chart conclusion",
             "endpoint_scale":"2^-768","inputs":PIN,"caps":CAP,"bracket":bounds,
             "checker_sha256":sha256(Path(__file__).read_bytes()).hexdigest(),
             "QH_scaled_chart":"v^4 Q# and v H#, preserving the left null evaluation line by column scalings",
             "adjugate":evidence,"forms_at_infinity_rule_out_exact_infinity":finite_by_forms,
             "projective_ratios":{n:x.enc() for n,x in project.items()}}
    if not project:
        receipt["status"]="ADJUGATE_RATIO_UNSEPARATED"
    else:
        alt=project.get("p1=1")
        if "p0=1" in project or finite_by_forms or (alt is not None and alt.sign()!=0):
            receipt["common_point_chart_status"]="FINITE_PROJECTIVE_POINT"
        elif alt is not None and alt.zero():
            receipt["common_point_chart_status"]="EXACT_PROJECTIVE_INFINITY"
        else:
            receipt["common_point_chart_status"]="INFINITY_OR_NEARBY_INCLUDED_IN_P1_NORMALIZATION"
        try:
            g=square_ingress(old,ing)
            ss=square_read(project,v,g)
        except Guard as err:
            receipt.update(status="SQUARE_INGRESS_UNSEPARATED",guard=str(err))
        else:
            signs={x.sign() for x in ss.values() if x.sign()!=0}
            need(len(signs)<=1 and (not signs or not any(x.zero() for x in ss.values())),
                 "different chart square reads disagree")
            if signs=={1}:
                status="POSITIVE_S0_EXCLUDES_THIS_BRACKETED_NONZERO_RELEASE"
            elif signs=={-1}:
                status="NEGATIVE_S0_PERMITS_NECESSARY_CONTRAST_ONLY"
            elif any(x.zero() for x in ss.values()):
                status="ZERO_S0_PERMITS_ZERO_CONTRAST_ONLY"
            else:
                status="S0_SIGN_UNSEPARATED"
            receipt.update(status=status,S0_by_chart={n:x.enc() for n,x in ss.items()},square_ingress=g[-1])
    receipt.update(counters=CT,total_ops=OPS,maximum_register_bits=BITS,
                   cofactors_read=NCOFACTOR,bisections=NBISECT)
    raw=json.dumps(receipt,sort_keys=True,separators=(",",":"))
    need(len(raw)<=CAP["receipt_bytes"],"bounded receipt size")
    print(raw)

if __name__=="__main__":
    main()
