#!/usr/bin/env python3
"""Held exact-enclosure Euclidean squarefreeness test on one archived R."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re

BASE="ai-generated/research/"
RCOEFF="erk12-raw18-19-degree14-directed-coefficients/receipt.json"
DEGREE_PROOF="63d7564e142be30c3d1b50c240105f413e3a599b4ce957ecfe2a06a1ad1595aa"
COEFFICIENT_CHECKER="de7a5a72b1dac90d3794d87c9b2d8a471bc236eba7ee60fdffce27661d4281c9"
PIN={
    RCOEFF:"014127340b962fb20f61f30cb25fddcb879fcc58b8277fe28e91ec1e16674ba3",
    "erk12-raw18-19-degree14-directed-coefficients/OBSERVED.md":"0dc61e461304cc76fc7b8223cf52502d900401d50f10dc2662bdf574899261da",
    "erk12-raw18-19-symmetric-degree14-projective-reduction/README.md":DEGREE_PROOF,
    "erk12-raw18-19-first-bracket-order11-unary-veto/README.md":"95002b831b7d862c5a4528137d99bcfb15c05d60362ef61d8b3c00020292e1cf",
}
N=14
INPUT_BITS=768
BITS=1024
S=1<<BITS
SHIFT=15
CAP={"euclidean_steps":14,"dyadic_ops":4096,"dyadic_divisions":256,
     "integer_register_bits":4096,"input_bytes_each":65536,"receipt_bytes":65536,
     "external_wall_seconds":20,"external_memory_mib":128}
CT={k:0 for k in ("read","scale","add","sub","mul","div","drop","multiplyback_check")}
OPS=0
PEAK=BITS+1
HEX=re.compile(r"-?0x[0-9a-f]+\Z")

def need(ok,label):
    if not ok:
        raise ArithmeticError(label)

def tick(k):
    global OPS
    OPS+=1
    CT[k]+=1
    need(OPS<=CAP["dyadic_ops"] and CT["div"]<=CAP["dyadic_divisions"],"bounded interval arithmetic")

def wide(*a):
    global PEAK
    PEAK=max(PEAK,*(abs(x).bit_length() for x in a))
    need(PEAK<=CAP["integer_register_bits"],"bounded integer register")

class I:
    __slots__=("lo","hi")
    def __init__(self,lo,hi):
        need(lo<=hi,"inconsistent interval")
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
        a=[x*y for x in (self.lo,self.hi) for y in (b.lo,b.hi)]
        wide(*a)
        return I(min(a)//S,-((-max(a))//S))
    def __truediv__(self,b):
        tick("div")
        need(b.sign()!=0,"unguarded interval division")
        a=[x*S for x in (self.lo,self.hi)]
        wide(*a)
        d=(b.lo,b.hi)
        return I(min(x//y for x in a for y in d),max(-((-x)//y) for x in a for y in d))
    def by(self,k):
        tick("scale")
        a,b=self.lo*k,self.hi*k
        return I(min(a,b),max(a,b))
    def zero(self):
        return self.lo==self.hi==0
    def sign(self):
        return int(self.lo>0)-int(self.hi<0)
    def enc(self):
        return [hex(self.lo),hex(self.hi)]

Z,O=I(0,0),I(S,S)

def read(v):
    need(isinstance(v,list) and len(v)==2 and all(isinstance(x,str) and len(x)<=1027
         and HEX.fullmatch(x) for x in v),"exact archived interval shape")
    tick("read")
    a,b=(int(x,16)<<(BITS-INPUT_BITS) for x in v)
    return I(a,b)

def authenticate(repo):
    r=None
    for path,h in PIN.items():
        with (repo/BASE/path).open("rb") as f:
            b=f.read(CAP["input_bytes_each"]+1)
        need(0<len(b)<=CAP["input_bytes_each"] and sha256(b).hexdigest()==h,"pinned bytes: "+path)
        if path==RCOEFF:
            r=json.loads(b)
    need(r is not None and r["status"]=="COEFFICIENT_ENCLOSURES_ONLY"
         and r["endpoint_scale"]=="2^-768" and r["checker_sha256"]==COEFFICIENT_CHECKER
         and r["degree_proof_sha256"]==DEGREE_PROOF
         and r["resultant_separated_coefficient_indices"]==list(range(N+1)),
         "accepted degree-fourteen coefficient receipt")
    a=[read(v) for v in r["resultant_t0_through_t14"]]
    need(len(a)==N+1 and all(x.sign()!=0 for x in a),"old separated coefficients including leading")
    # Independent constant-term anchor from the accepted two archived roots.
    r0=read(r["resultant_t0_independent_anchor"])
    need(max(r0.lo,a[0].lo)<=min(r0.hi,a[0].hi) and r0.sign()==a[0].sign()!=0,
         "independent original nonidentity anchor")
    return a

def monic(a):
    h=a[-1]
    need(h.sign()!=0,"unguarded true leading coefficient")
    return [x/h for x in a[:-1]]+[O]

def contain0(x,label):
    tick("multiplyback_check")
    need(x.lo<=0<=x.hi,"exact division consistency mismatch: "+label)

def div_monic(a,b):
    m,n=len(a)-1,len(b)-1
    need(m>n>=1 and b[-1].lo==b[-1].hi==S,"ordered monic division ingress")
    r=a[:]
    q=[Z]*(m-n+1)
    for j in range(m-n,-1,-1):
        k=j+n
        x=r[k]
        q[j]=x
        for i in range(n):
            r[j+i]=r[j+i]-x*b[i]
        # Analytic cancellation: the monic leading term is exactly (1)*x
        # and x is THIS coefficient. No zero is inferred from overlap.
        tick("drop")
        r[k]=Z
    low=r[:n]
    back=[Z]*(m+1)
    for i,x in enumerate(q):
        for j,y in enumerate(b):
            back[i+j]=back[i+j]+x*y
    for i,x in enumerate(low):
        back[i]=back[i]+x
    for i,(x,y) in enumerate(zip(a,back,strict=True)):
        contain0(x-y,f"degree pair {m},{n}, slot {i}")
    exact_trims=0
    while low and low[-1].zero():
        low.pop()
        exact_trims+=1
    return q,low,exact_trims

def euclidean(old):
    g=[a.by(1<<(SHIFT*i)) for i,a in enumerate(old)]
    d=[g[i].by(i) for i in range(1,N+1)]
    lead=[g[-1].enc(),d[-1].enc()]
    a,b=monic(g),monic(d)
    rows=[]
    for _ in range(CAP["euclidean_steps"]):
        q,r,trims=div_monic(a,b)
        row={"degree_pair":[len(a)-1,len(b)-1],"quotient":[x.enc() for x in q],
             "exact_zero_remainder_slots_trimmed":trims,"multiplyback_coefficients_checked":len(a)}
        if not r:
            rows.append(dict(row,remainder="EXACT_ZERO"))
            return {"status":"CERTIFIED_NONSQUAREFREE_EXACT_ZERO_REMAINDER",
                    "nonconstant_gcd_degree":len(b)-1,"initial_preconditioned_leading":lead,"chain":rows}
        h=r[-1]
        rows.append(dict(row,last_remainder_index=len(r)-1,last_remainder_coefficient=h.enc(),
                         certified_remainder_degree=(len(r)-1 if h.sign()!=0 else None)))
        if h.sign()==0:
            return {"status":"UNRESOLVED_REMAINDER_DEGREE","initial_preconditioned_leading":lead,"chain":rows}
        if len(r)==1:
            return {"status":"CERTIFIED_SQUAREFREE_NONZERO_CONSTANT_REMAINDER",
                    "gcd_degree":0,"terminal_true_constant_enclosure":h.enc(),
                    "initial_preconditioned_leading":lead,"chain":rows}
        need(len(r)<len(b),"strict exact degree drop")
        a,b=b,monic(r)
    raise ArithmeticError("Euclidean step cap")

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--repo",required=True,type=Path)
    a=p.parse_args()
    r=euclidean(authenticate(a.repo))
    r.update({"scope":"authenticated normalized raw18/19 degree-fourteen eliminant only",
              "method":"monic Euclidean chain on G(x)=R(2^15 x) and its true derivative",
              "interval_scale":"2^-1024; exact lift of input endpoints at 2^-768",
              "meaning":"terminal nonzero constant proves nonzero Sylvester resultant, not a computed determinant value",
              "not_claimed":"no root isolation, coefficient reconstruction, or tableau check",
              "inputs":PIN,"checker_sha256":sha256(Path(__file__).read_bytes()).hexdigest(),
              "caps":CAP,"counters":CT,"total_ops":OPS,"maximum_integer_bits":PEAK})
    out=json.dumps(r,sort_keys=True,separators=(",",":"))
    need(len(out)<=CAP["receipt_bytes"],"bounded receipt")
    print(out)

if __name__=="__main__":
    main()
