#!/usr/bin/env python3
"""Held coefficient-only quadratic test for the distinct ERK12 raw15/19 move."""
import argparse
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path
import re

BASE="ai-generated/research/"
OLD="erk12-size6-release-fixed-fold/receipt.json"
TOLD="erk12-raw18-19-zero-release-invariant-gate/receipt.json"
GA="71de422ff852d87730fe58686b9625470766341a9fb544e947b91d33df991fbe"
PIN={
    OLD:"d60acd30aa1b74824dc347da7148cef2eb1e9ba713874ff9c87bfd6f6e09eeb6",
    TOLD:"71995b3c0d147117f942dbb093c9fdf92e977901bef9ac2c0ec1b1ff8d6733af",
    "erk12-raw18-19-host-only-erasure-entire-chart/README.md":"e9bbb18f0d816d98edacfdefa41db32b8d9912888e2fe1f8538ebb41a7370b57",
    "erk12-raw18-19-symmetric-degree14-projective-reduction/README.md":"63d7564e142be30c3d1b50c240105f413e3a599b4ce957ecfe2a06a1ad1595aa",
}
PREC=768
S=1<<PREC
REPS=(10,11,12,13,14,15,16,18,19)
D,W,E=15,18,19
CAP={"ops":2048,"interval_divisions":128,"roots":1,"register_bits":4096,
     "input_bytes_each":65536,"receipt_bytes":32768,"maximum_integral_degree":11,
     "external_wall_seconds":15,"external_memory_mib":128}
CT={k:0 for k in ("read","add","sub","scale","multiply","divide","meet","sqrt")}
OPS,BITS=0,PREC+1
HEX=re.compile(r"-?0x[0-9a-f]+\Z")

def need(b,label):
    if not b:
        raise ArithmeticError(label)

def tick(k):
    global OPS
    OPS+=1
    CT[k]+=1
    need(OPS<=CAP["ops"] and CT["divide"]<=CAP["interval_divisions"] and
         CT["sqrt"]<=CAP["roots"],"bounded quadratic arithmetic")

def wide(*x):
    global BITS
    BITS=max(BITS,*(abs(n).bit_length() for n in x))
    need(BITS<=CAP["register_bits"],"bounded integer register")

class I:
    __slots__=("lo","hi")
    def __init__(self,lo,hi):
        need(lo<=hi,"incompatible exact intervals")
        wide(lo,hi)
        self.lo,self.hi=lo,hi
    def __add__(self,b):
        tick("add")
        return I(self.lo+b.lo,self.hi+b.hi)
    def __sub__(self,b):
        tick("sub")
        return I(self.lo-b.hi,self.hi-b.lo)
    def by(self,n):
        tick("scale")
        a,b=self.lo*n,self.hi*n
        return I(min(a,b),max(a,b))
    def __mul__(self,b):
        tick("multiply")
        p=[x*y for x in (self.lo,self.hi) for y in (b.lo,b.hi)]
        wide(*p)
        return I(min(p)//S,-((-max(p))//S))
    def sq(self):
        tick("multiply")
        a,b=self.lo*self.lo,self.hi*self.hi
        wide(a,b)
        return I((0 if self.lo<=0<=self.hi else min(a,b))//S,-((-max(a,b))//S))
    def __truediv__(self,b):
        need(b.sign()!=0,"unseparated exact divisor")
        tick("divide")
        a=[x*S for x in (self.lo,self.hi)]
        wide(*a)
        d=(b.lo,b.hi)
        return I(min(x//y for x in a for y in d),max(-((-x)//y) for x in a for y in d))
    def by_integral(self,n):
        need(1<=n<=CAP["maximum_integral_degree"]+1,"small exact monomial divisor")
        tick("divide")
        return I(self.lo//n,-((-self.hi)//n))
    def sqrt(self):
        need(self.lo>=0,"unseparated real square root")
        tick("sqrt")
        a,b=self.lo*S,self.hi*S
        wide(a,b)
        l,r=isqrt(a),isqrt(b)
        return I(l,r+int(r*r!=b))
    def meet(self,b):
        tick("meet")
        return I(max(self.lo,b.lo),min(self.hi,b.hi))
    def zero(self):
        return self.lo==self.hi==0
    def sign(self):
        return int(self.lo>0)-int(self.hi<0)
    def enc(self):
        return [hex(self.lo),hex(self.hi)]

Z,O,A0,RHO=I(0,0),I(S,S),I(S//4,S//4),I(S//2,S//2)

def read(v):
    need(isinstance(v,list) and len(v)==2 and all(isinstance(x,str) and len(x)<=260
         and HEX.fullmatch(x) for x in v),"old dyadic endpoint shape")
    tick("read")
    return I(*(int(x,16) for x in v))

def auth(path,h):
    with path.open("rb") as f:
        b=f.read(CAP["input_bytes_each"]+1)
    need(0<len(b)<=CAP["input_bytes_each"] and sha256(b).hexdigest()==h,"pinned bytes: "+str(path))
    return b

def ingress(repo,proof):
    auth(proof,GA)
    db={}
    for p,h in PIN.items():
        b=auth(repo/BASE/p,h)
        if p in (OLD,TOLD):
            db[p]=json.loads(b)
    old,g=db[OLD],db[TOLD]
    need(old["endpoint_format"]=="hex endpoints, scaled by 2^-768" and old["repeated_group"]==16
         and tuple(x["rep"] for x in old["scalar_groups"])==REPS,"actual old scalar groups")
    need(g["endpoint_scale"]=="2^-768" and g["sign"]==1 and
         g["status"]=="NONZERO_INVARIANT_GATE_EXCLUDES_ZERO_RELEASE_WITHIN_GUARDS",
         "accepted signed old-18/19 invariant")
    val=read(g["T"])
    need(val.lo>0 and len(g["Ah_Bh_P0_P1_shared"])==4,"old strict sign and named integrals")
    ah,bh=map(read,g["Ah_Bh_P0_P1_shared"][:2])
    c={x["rep"]:read(x["clock"]) for x in old["scalar_groups"]}
    w={x["rep"]:read(x["weight"]) for x in old["scalar_groups"]}
    om={x["rep"]:read(x["nodal_derivative"]) for x in old["scalar_groups"]}
    c[13]=c[13].meet(O)
    for i,k in enumerate(REPS):
        need(w[k].sign()!=0 and (c[k]*(c[k]-A0)*(c[k]-RHO)).sign()!=0,"old live contact-separated support")
        for j in REPS[i+1:]:
            need((c[k]-c[j]).sign()!=0,"old distinct labels")
    return c,w,om,ah,bh,val

def total(xs):
    v=Z
    for x in xs:
        v=v+x
    return v

def prod(xs):
    v=O
    for x in xs:
        v=v*x
    return v

def pmul(a,b):
    v=[Z]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x.zero():
            continue
        for j,y in enumerate(b):
            if not y.zero():
                v[i+j]=v[i+j]+x*y
    return v

def factors(s):
    p=[O]
    for x in s:
        p=pmul(p,[x.by(-1),O])
    return p

def integrate(p):
    need(len(p)-1<=CAP["maximum_integral_degree"],"bounded monomial degree")
    return total(v.by_integral(i+1) for i,v in enumerate(p))

def build(c,w,om,ah,bh,told):
    d,e,w0=c[D],c[E],c[W]
    s0,p0=d+e,d*e
    fixed=tuple(j for j in REPS if j not in (D,E))
    P=factors((Z,A0)+tuple(c[j] for j in fixed))
    Q=factors((Z,A0)+tuple(c[j] for j in fixed if j!=W))
    need(len(P)==10 and len(Q)==9,"fixed P and P/(X-w0) degrees")
    oldg={}
    for j in (D,E,W):
        u=om[j].meet(prod(c[j]-c[k] for k in REPS if k!=j))
        oldg[j]=w[j]*c[j]*(c[j]-A0)*u
        need(oldg[j].sign()!=0,"old moving or stationary numerator")
    a,b=oldg[D],oldg[E]
    C=integrate(P).meet((a-b)/(d-e))
    V=integrate([Z]+P).meet(a+e*C).meet(b+d*C)
    K=V-C*RHO
    L0=[p0,s0.by(-1),O]
    g0=oldg[W].meet(integrate(pmul(Q,L0)))
    gw1=integrate(pmul(Q,[V.by(-1),C]))
    drift=(a*b+(C*w0-V)*g0)/((w0-d)*(w0-e))
    gw1=gw1.meet(drift)
    gam=(V*(s0-RHO)-C*p0).meet(integrate(pmul(P,[Z,RHO.by(-1),O])))
    J0=(C*p0).by(-1)-RHO*V+RHO*C*s0
    J0=J0.meet(gam-K*s0)
    D0=bh*K-ah*gam
    Fw=(bh-ah*w0)*(w0-RHO)
    Fe=(bh-ah*e)*(e-RHO)
    W0=g0*Fw-bh*J0-ah*K*p0
    W1=gw1*Fw-bh*C*K+ah*K*V
    anchor=(W0-D0*e).meet(g0*Fw-b*Fe).meet((e-w0)*told)
    need(anchor.sign()!=0,"nonidentity old assigned anchor")
    W0=W0.meet(anchor+D0*e)
    D2=D0.sq()
    r0=W0.sq()-D0*s0*W0+D2*p0
    r1=(W0*W1).by(2)-D0*(s0*W1-C*W0)-D2*V
    r2=(W1.sq()+D0*C*W1).meet(W1*(W1+D0*C))
    via_w=pmul([W0,W1],[W0,W1])
    via_s=pmul([s0,C.by(-1)],[W0,W1])
    via_p=[D2*p0,(D2*V).by(-1),Z]
    coeff=[v.meet(x-D0*y+z) for v,x,y,z in zip((r0,r1,r2),via_w,via_s,via_p,strict=True)]
    return coeff,D0,W0,W1,s0,C,{"A":a.enc(),"B":b.enc(),"C":C.enc(),"V":V.enc(),
        "g_stationary_w0_at_zero":g0.enc(),"g_stationary_w0_slope":gw1.enc(),
        "old_assigned_anchor":anchor.enc(),"Ah":ah.enc(),"Bh":bh.enc(),
        "D0":D0.enc(),"W0":W0.enc(),"W1":W1.enc()}

def classify(p,d,a,b,s0,c):
    p0,p1,p2=p
    info={}
    if p2.sign()!=0:
        info["exact_degree"]=2
        disc=p1.sq()-(p2*p0).by(4)
        info["discriminant"]=disc.enc()
        if disc.hi<0:
            return dict(info,status="NO_REAL_QUADRATIC_PARAMETER_EXCLUDES_SCOPED_CHART",real_parameter_count=0)
        if disc.lo>0:
            s=disc.sqrt()
            roots=((p1.by(-1)-s)/p2.by(2),(p1.by(-1)+s)/p2.by(2))
        elif disc.zero():
            roots=(p1.by(-1)/p2.by(2),)
        else:
            return dict(info,status="UNSEPARATED_DISCRIMINANT_NO_EXCLUSION")
    elif p2.zero() and p1.sign()!=0:
        info["exact_degree"]=1
        roots=(p0.by(-1)/p1,)
    elif p2.zero() and p1.zero() and p0.sign()!=0:
        return {"status":"NONZERO_CONSTANT_EXCLUDES_SCOPED_CHART","exact_degree":0,"real_parameter_count":0}
    else:
        return {"status":"UNSEPARATED_DEGREE_NO_EXCLUSION"}
    rr=[]
    for t in sorted(roots,key=lambda x:x.lo):
        row={"t":t.enc()}
        if d.sign()!=0:
            r=(a+b*t)/d
            row.update(late_raw19_clock_by_projection=r.enc(),early_raw15_clock_by_projection=(s0-c*t-r).enc())
        rr.append(row)
    return dict(info,status="CERTIFIED_REAL_NECESSARY_PARAMETERS_ONLY",real_parameter_count=len(rr),parameters=rr)

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--repo",required=True,type=Path)
    p.add_argument("--gate-proof",required=True,type=Path)
    args=p.parse_args()
    co,d,a,b,s,C,g=build(*ingress(args.repo,args.gate_proof))
    r=classify(co,d,a,b,s,C)
    r.update({"scope":"one raw15/19 two-mover chart with fixed nine-row front and true size-five ingress",
              "not_claimed":"any projected parameter or clock need only be necessary, never a tableau",
              "endpoint_scale":"2^-768","coefficients_t0_t1_t2":[x.enc() for x in co],
              "ingress":g,"inputs":PIN,"gate_proof_sha256":GA,
              "checker_sha256":sha256(Path(__file__).read_bytes()).hexdigest(),
              "caps":CAP,"counters":CT,"maximum_integer_bits":BITS,"total_ops":OPS})
    z=json.dumps(r,sort_keys=True,separators=(",",":"))
    need(len(z)<=CAP["receipt_bytes"],"bounded receipt")
    print(z)

if __name__=="__main__":
    main()
