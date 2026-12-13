#!/usr/bin/env python3
"""Held one-scalar zero-release gate for the real ERK12 raw18/19 chart."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re

BASE="ai-generated/research/"
OLD="erk12-size6-release-fixed-fold/receipt.json"
SQ="erk12-raw18-19-eliminant-squarefree/receipt.json"
GATE_PROOF="553e2870be2190626feb64cfd6bfaea32408644ab190f31f0f6c260359a80348"
PIN={
    OLD:"d60acd30aa1b74824dc347da7148cef2eb1e9ba713874ff9c87bfd6f6e09eeb6",
    SQ:"f8fc19d6877b256498efff9954a1c25d76cd479519a3eceb1ed628679cbe6dad",
    "erk12-raw18-19-eliminant-squarefree/README.md":"2962dee0351e317e801a33b9d6c12c89fbfacc2f8ab506e54f4ad00f914f4c84",
    "erk12-raw18-19-symmetric-degree14-projective-reduction/README.md":"63d7564e142be30c3d1b50c240105f413e3a599b4ce957ecfe2a06a1ad1595aa",
    "erk12-f9-offmesh-interleaved-repeat-twelve/README.md":"cd3eb15c1a0657a4d1cdbaf9604eb973f8a9a3d0416ccf83a27791e36721c9b3",
    "erk12-ordinary20-fold13-profile-preserving-veto/README.md":"9140c60436c5d7be113ecae8ceb7aee33218db59c2d3a9548d2a9e67350dcda8",
    "erk12-size6-release-unary-first-level-hankel/README.md":"50f635086f1dd774b6cfaf058d0a1209071181fd4fa6e683e5857ec153e271ed",
}
PREC=768
S=1<<PREC
REPS=(10,11,12,13,14,15,16,18,19)
EARLY=(10,11,12,13,14)
LATE=(15,16,18,19)
CAP={"ops":2048,"divisions":128,"register_bits":4096,"each_input_bytes":65536,
     "receipt_bytes":32768,"old_quadrature_sites":4,"highest_integrand_degree":11,
     "external_wall_seconds":15,"external_memory_mib":128}
CT={k:0 for k in ("read","add","sub","mul","scale","div","meet")}
OPS,PEAK=0,PREC+1
HEX=re.compile(r"-?0x[0-9a-f]+\Z")

def need(ok,label):
    if not ok:
        raise ArithmeticError(label)

def tick(k):
    global OPS
    OPS+=1
    CT[k]+=1
    need(OPS<=CAP["ops"] and CT["div"]<=CAP["divisions"],"bounded scalar interval arithmetic")

def bits(*a):
    global PEAK
    PEAK=max(PEAK,*(abs(x).bit_length() for x in a))
    need(PEAK<=CAP["register_bits"],"bounded scalar register")

class I:
    __slots__=("lo","hi")
    def __init__(self,lo,hi):
        need(lo<=hi,"inconsistent outward enclosures")
        bits(lo,hi)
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
        bits(*a)
        return I(min(a)//S,-((-max(a))//S))
    def by(self,n):
        tick("scale")
        a,b=self.lo*n,self.hi*n
        return I(min(a,b),max(a,b))
    def div(self,n):
        tick("div")
        need(1<=n<=CAP["highest_integrand_degree"]+1,"small integration divisor")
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

Z,O,A,RHO=I(0,0),I(S,S),I(S//4,S//4),I(S//2,S//2)

def read(v):
    need(isinstance(v,list) and len(v)==2 and all(isinstance(x,str) and len(x)<=260
         and HEX.fullmatch(x) for x in v),"old dyadic pair shape")
    tick("read")
    return I(*(int(x,16) for x in v))

def total(xs):
    u=Z
    for x in xs:
        u=u+x
    return u

def prod(xs):
    u=O
    for x in xs:
        u=u*x
    return u

def auth(path,h):
    with path.open("rb") as f:
        b=f.read(CAP["each_input_bytes"]+1)
    need(0<len(b)<=CAP["each_input_bytes"] and sha256(b).hexdigest()==h,"pinned bytes: "+str(path))
    return b

def ingress(repo,gate_proof):
    auth(gate_proof,GATE_PROOF)
    old,sq=None,None
    for p,h in PIN.items():
        b=auth(repo/BASE/p,h)
        if p==OLD:
            old=json.loads(b)
        elif p==SQ:
            sq=json.loads(b)
    need(old is not None and sq is not None and sq["gcd_degree"]==0
         and sq["status"]=="CERTIFIED_SQUAREFREE_NONZERO_CONSTANT_REMAINDER",
         "published squarefree certificate provenance")
    need(old["endpoint_format"]=="hex endpoints, scaled by 2^-768" and old["repeated_group"]==16
         and tuple(g["rep"] for g in old["scalar_groups"])==REPS,"authentic original scalar group order")
    c={g["rep"]:read(g["clock"]) for g in old["scalar_groups"]}
    w={g["rep"]:read(g["weight"]) for g in old["scalar_groups"]}
    c[13]=c[13].meet(O)  # pinned literal old raw13/20 clock one
    for i,j in enumerate(REPS):
        need(w[j].sign()!=0,"old live group")
        need((c[j]*(c[j]-A)*(c[j]-RHO)).sign()!=0,"old contact guard")
        for k in REPS[i+1:]:
            need((c[j]-c[k]).sign()!=0,"old nine distinct suffix labels")
    return c,w

def pmul(a,b):
    out=[Z]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x.zero():
            continue
        for j,y in enumerate(b):
            if not y.zero():
                out[i+j]=out[i+j]+x*y
    return out

def factors(rs):
    p=[O]
    for x in rs:
        p=pmul(p,[x.by(-1),O])
    return p

def integral(p):
    need(len(p)-1<=CAP["highest_integrand_degree"],"degree-eleven integral cap")
    return total(x.div(j+1) for j,x in enumerate(p))

def direct(c):
    gamma=c[16]
    P5=tuple(c[j] for j in EARLY)
    h=factors((Z,A,RHO)+P5)
    P=factors((Z,A,gamma)+P5+(c[15],))
    need(len(h)==9 and len(P)==10,"true h/P degrees")
    Jh=[Z]+[x.div(j+1) for j,x in enumerate(h)]
    ah_poly=pmul(Jh,[gamma.by(-1),O])
    p0_poly=pmul(P,[RHO.by(-1),O])
    a=(integral(ah_poly),integral([Z]+ah_poly),integral(p0_poly),integral([Z]+p0_poly))
    moments=[integral([Z]*j+h) for j in range(4)]
    return a,moments

def from_old_quadrature(c,w):
    gamma,z=c[16],c[15]
    h_roots=(Z,A,RHO)+tuple(c[j] for j in EARLY)
    m=[Z]*4
    used=0
    for j in LATE:
        used+=1
        x=c[j]
        term=w[j]*prod(x-a for a in h_roots)
        for k in range(4):
            m[k]=m[k]+term
            if k<3:
                term=term*x
    need(used==CAP["old_quadrature_sites"],"only four nonzero old quadrature values")
    # For the true old degree-eleven rule, h=0 at the other seven
    # scalar sites (two weighted forward contacts and raws 10..14).
    # Fubini supplies Ah,Bh; the exact fixed identity
    # (X-rho) P = (X-gamma)(X-c15) h supplies P0,P1.
    m0,m1,m2,m3=m
    ah=(m0-m2).div(2)-gamma*(m0-m1)
    bh=(m0-m3).div(3)-gamma*(m0-m2).div(2)
    s,p=gamma+z,gamma*z
    p0=m2-s*m1+p*m0
    p1=m3-s*m2+p*m1
    return (ah,bh,p0,p1),m

def scalar(z):
    ah,bh,p0,p1=z
    return ah*p1-bh*p0

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--repo",required=True,type=Path)
    p.add_argument("--gate-proof",required=True,type=Path)
    a=p.parse_args()
    c,w=ingress(a.repo,a.gate_proof)
    p,m0=direct(c)
    q,m1=from_old_quadrature(c,w)
    moments=[x.meet(y) for x,y in zip(m0,m1,strict=True)]
    shared=tuple(x.meet(y) for x,y in zip(p,q,strict=True))
    t0,t1=scalar(p),scalar(q)
    ans=t0.meet(t1).meet(scalar(shared))
    label=("NONZERO_INVARIANT_GATE_EXCLUDES_ZERO_RELEASE_WITHIN_GUARDS" if ans.sign()!=0
           else "INVARIANT_GATE_SIGN_UNSEPARATED_NO_EXCLUSION")
    r={"status":label,"scope":"only live scalar-group, two-mover raw18/19 zero release after endpoint erasure",
       "not_claimed":"no conclusion about collisions, dead pooled or fixed groups, or unrestricted ERK12",
       "formula":"T=Ah*P1-Bh*P0, Pj=integral(X^j*(X-rho)*P)",
       "endpoint_scale":"2^-768","T":ans.enc(),"sign":ans.sign(),
       "independent_scalar_reads":[t0.enc(),t1.enc()],
       "Ah_Bh_P0_P1_shared":[x.enc() for x in shared],
       "four_h_moments_shared":[x.enc() for x in moments],"old_active_receivers":LATE,
       "inputs":PIN,"gate_proof_sha256":GATE_PROOF,
       "checker_sha256":sha256(Path(__file__).read_bytes()).hexdigest(),
       "caps":CAP,"counters":CT,"total_ops":OPS,"maximum_integer_bits":PEAK}
    out=json.dumps(r,sort_keys=True,separators=(",",":"))
    need(len(out)<=CAP["receipt_bytes"],"bounded scalar receipt")
    print(out)

if __name__=="__main__":
    main()
