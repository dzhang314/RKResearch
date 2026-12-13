#!/usr/bin/env python3
"""Held three-integral wedge at the sole noncolliding raw15/19 parameter."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re

BASE="ai-generated/research/"
OLD="erk12-size6-release-fixed-fold/receipt.json"
OLD_H="erk12-raw18-19-zero-release-invariant-gate/receipt.json"
CAND="erk12-raw15-19-two-mover-quadratic-gate/receipt.json"
PROOF="eaac8a07975605c103d0164345dbc91ba1009f5454a3b01ca67da36856559e88"
PIN={
    OLD:"d60acd30aa1b74824dc347da7148cef2eb1e9ba713874ff9c87bfd6f6e09eeb6",
    OLD_H:"71995b3c0d147117f942dbb093c9fdf92e977901bef9ac2c0ec1b1ff8d6733af",
    CAND:"6c75a64b5f3f66856d155dea9d228d027e67bafbe1ca9116f93c1b81ca8d5cbb",
    "erk12-raw15-19-two-mover-quadratic-gate/README.md":"71de422ff852d87730fe58686b9625470766341a9fb544e947b91d33df991fbe",
    "erk12-raw18-19-host-only-erasure-entire-chart/README.md":"e9bbb18f0d816d98edacfdefa41db32b8d9912888e2fe1f8538ebb41a7370b57",
}
BITS=768
S=1<<BITS
REPS=(10,11,12,13,14,15,16,18,19)
EARLY=(10,11,12,13)
OLD_VISITS=(14,15,16,18,19)
CAP={"interval_ops":1536,"integer_divisions":128,"register_bits":4096,
     "per_input_bytes":65536,"receipt_bytes":32768,"integral_degree":11,
     "old_quadrature_slots":5,"external_wall_seconds":15,"external_memory_mib":128}
CT={k:0 for k in ("read","scale","add","sub","mul","divide","meet")}
NOPS,PEAK=0,BITS+1
HEX=re.compile(r"-?0x[0-9a-f]+\Z")

def need(ok,label):
    if not ok:
        raise ArithmeticError(label)

def tick(k):
    global NOPS
    NOPS+=1
    CT[k]+=1
    need(NOPS<=CAP["interval_ops"] and CT["divide"]<=CAP["integer_divisions"],
         "bounded one-wedge arithmetic")

def wide(*x):
    global PEAK
    PEAK=max(PEAK,*(abs(a).bit_length() for a in x))
    need(PEAK<=CAP["register_bits"],"bounded exact register")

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
    def __mul__(self,b):
        tick("mul")
        p=[x*y for x in (self.lo,self.hi) for y in (b.lo,b.hi)]
        wide(*p)
        return I(min(p)//S,-((-max(p))//S))
    def by(self,n):
        tick("scale")
        x,y=self.lo*n,self.hi*n
        return I(min(x,y),max(x,y))
    def div(self,n):
        tick("divide")
        need(1<=n<=CAP["integral_degree"]+1,"bounded positive integration divisor")
        return I(self.lo//n,-((-self.hi)//n))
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
         and HEX.fullmatch(x) for x in v),"archived exact dyadic pair")
    tick("read")
    return I(*(int(x,16) for x in v))

def auth(path,h):
    with path.open("rb") as f:
        b=f.read(CAP["per_input_bytes"]+1)
    need(0<len(b)<=CAP["per_input_bytes"] and sha256(b).hexdigest()==h,"pinned bytes "+str(path))
    return b

def ingress(repo,proof):
    auth(proof,PROOF)
    data={}
    for p,h in PIN.items():
        b=auth(repo/BASE/p,h)
        if p in (OLD,OLD_H,CAND):
            data[p]=json.loads(b)
    old,s,g=data[OLD],data[OLD_H],data[CAND]
    need(old["endpoint_format"]=="hex endpoints, scaled by 2^-768" and old["repeated_group"]==16
         and tuple(x["rep"] for x in old["scalar_groups"])==REPS,"original suffix group order")
    need(s["sign"]==1 and s["endpoint_scale"]=="2^-768" and len(s["Ah_Bh_P0_P1_shared"])==4,
         "unchanged Ah,Bh from accepted old h")
    ah,bh=map(read,s["Ah_Bh_P0_P1_shared"][:2])
    need(g["status"]=="CERTIFIED_REAL_NECESSARY_PARAMETERS_ONLY" and
         g["endpoint_scale"]=="2^-768" and g["exact_degree"]==2 and g["real_parameter_count"]==2
         and len(g["parameters"])==2 and read(g["ingress"]["D0"]).sign()!=0,
         "accepted degree two with distinct projected label reads")
    first,second=g["parameters"]
    t=read(first["t"])
    t2=read(second["t"])
    need(t.hi<t2.lo,"known first/second parameter order")
    u=read(first["early_raw15_clock_by_projection"])
    r=read(first["late_raw19_clock_by_projection"])
    need(183*(S//256)<u.lo<=u.hi<184*(S//256) and 68*(S//256)<r.lo<=r.hi<69*(S//256),
         "pinned first candidate label bands")
    c={x["rep"]:read(x["clock"]) for x in old["scalar_groups"]}
    w={x["rep"]:read(x["weight"]) for x in old["scalar_groups"]}
    c[13]=c[13].meet(O)
    need(r.hi<c[18].lo,"first is not the proved collision root")
    fixed=[Z,A0,RHO]+[c[j] for j in REPS if j not in (15,19)]
    need((u-r).sign()!=0 and all((x-z).sign()!=0 for z in fixed for x in (u,r)),
         "surviving label sites are distinct and off all fixed contacts")
    need(all(x.sign()!=0 for x in w.values()),"original old quadrature mass guard only")
    return c,w,ah,bh,u,r,t

def total(a):
    v=Z
    for x in a:
        v=v+x
    return v

def prod(a):
    v=O
    for x in a:
        v=v*x
    return v

def pmul(a,b):
    out=[Z]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x.zero():
            continue
        for j,y in enumerate(b):
            if not y.zero():
                out[i+j]=out[i+j]+x*y
    return out

def integrate(a):
    need(len(a)-1<=CAP["integral_degree"],"true integration degree at most eleven")
    return total(x.div(i+1) for i,x in enumerate(a))

def direct(c):
    roots=(Z,A0,RHO)+tuple(c[i] for i in EARLY)
    h=[O]
    for x in roots:
        h=pmul(h,[x.by(-1),O])
    need(len(h)==8,"h prime true degree seven")
    Jh=[Z]+[a.div(i+1) for i,a in enumerate(h)]
    b=pmul(Jh,[c[16].by(-1),O])
    return [integrate([Z]*i+b) for i in range(3)],[integrate([Z]*k+h) for k in range(5)]

def old_quadrature(c,w):
    roots=(Z,A0,RHO)+tuple(c[i] for i in EARLY)
    m=[Z]*5
    n=0
    for j in OLD_VISITS:
        z=c[j]
        v=w[j]*prod(z-x for x in roots)
        n+=1
        for k in range(5):
            m[k]=m[k]+v
            if k<4:
                v=v*z
    need(n==CAP["old_quadrature_slots"],"exact five possible old nonzero evaluations")
    gamma=c[16]
    j=[(m[0]-m[k+2]).div(k+2)-gamma*(m[0]-m[k+1]).div(k+1) for k in range(3)]
    return j,m

def wedge(js,ah,bh,u):
    j0,j1,j2=js
    return ah*(j2-u*j1)-bh*(j1-u*j0)

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--repo",required=True,type=Path)
    p.add_argument("--wedge-proof",required=True,type=Path)
    a=p.parse_args()
    c,w,ah,bh,u,r,t=ingress(a.repo,a.wedge_proof)
    jl,ml=direct(c)
    jr,mr=old_quadrature(c,w)
    js=[x.meet(y) for x,y in zip(jl,jr,strict=True)]
    ms=[x.meet(y) for x,y in zip(ml,mr,strict=True)]
    j0,j1,j2=js
    affine=(ah*j2-bh*j1,bh*j0-ah*j1)
    left,right=wedge(jl,ah,bh,u),wedge(jr,ah,bh,u)
    ans=left.meet(right).meet(affine[0]+u*affine[1])
    state=("NONZERO_WEDGE_EXCLUDES_SOLE_NONCOLLIDING_PROJECTED_PARAMETER" if ans.sign()!=0
           else "WEDGE_SIGN_UNSEPARATED_NO_EXCLUSION")
    out={"status":state,"scope":"only the raw15/19 chart with fixed forward support and truthful size-five ingress",
         "not_claimed":"no other mover pair, earlier release, or unrestricted ERK12 conclusion",
         "endpoint_scale":"2^-768","Wedge":ans.enc(),"sign":ans.sign(),
         "source_candidate":{"t":t.enc(),"u_raw15":u.enc(),"r_raw19":r.enc()},
         "independent_wedge_reads":[left.enc(),right.enc()],"affine_wedge_in_u":[x.enc() for x in affine],
         "same_old_Ah_Bh":[ah.enc(),bh.enc()],"joined_j0_j1_j2":[x.enc() for x in js],
         "joined_hprime_moments_m0_through_m4":[x.enc() for x in ms],"old_weight_visits":OLD_VISITS,
         "inputs":PIN,"wedge_proof_sha256":PROOF,"caps":CAP,"counters":CT,"total_ops":NOPS,
         "maximum_register_bits":PEAK,"checker_sha256":sha256(Path(__file__).read_bytes()).hexdigest()}
    x=json.dumps(out,sort_keys=True,separators=(",",":"))
    need(len(x)<=CAP["receipt_bytes"],"bounded wedge receipt")
    print(x)

if __name__=="__main__":
    main()
