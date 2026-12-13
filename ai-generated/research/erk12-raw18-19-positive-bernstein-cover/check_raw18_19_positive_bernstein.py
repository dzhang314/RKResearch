#!/usr/bin/env python3
"""Held coefficient-only positive-half-line cover of the raw18/19 eliminant."""
import argparse
from collections import deque
from hashlib import sha256
import json
from math import comb, gcd
from pathlib import Path
import re

BASE="ai-generated/research/"
RECEIPT="erk12-raw18-19-degree14-directed-coefficients/receipt.json"
DEGREE_PROOF="63d7564e142be30c3d1b50c240105f413e3a599b4ce957ecfe2a06a1ad1595aa"
COEFFICIENT_CHECKER="de7a5a72b1dac90d3794d87c9b2d8a471bc236eba7ee60fdffce27661d4281c9"
PIN={
    RECEIPT:"014127340b962fb20f61f30cb25fddcb879fcc58b8277fe28e91ec1e16674ba3",
    "erk12-raw18-19-degree14-directed-coefficients/OBSERVED.md":"0dc61e461304cc76fc7b8223cf52502d900401d50f10dc2662bdf574899261da",
    "erk12-raw18-19-degree14-directed-coefficients/README.md":"0e13a1b47928a254b953ae12dd3d9988996ccaaf827ed829027286d307b9dcbd",
    "erk12-raw18-19-symmetric-degree14-projective-reduction/README.md":DEGREE_PROOF,
    "erk12-raw18-19-three-point-projective-screen/receipt.json":"2d69c72bd7fa19bd28778d57571d37052cf8a8ef680d9394ccee31c055d423f4",
}
N=14
PREC=768
S=1<<PREC
CAP={"cells":32,"depth":12,"dyadic_operations":5000,"register_bits":4096,
     "input_each_bytes":65536,"output_bytes":65536,"external_wall_seconds":20,
     "external_memory_mib":128}
COUNT={k:0 for k in ("read","halve","integer_divide","direct_term","meet")}
OPS=0
BITS=PREC+1
HEX=re.compile(r"-?0x[0-9a-f]+\Z")

def need(p,label):
    if not p:
        raise ArithmeticError(label)

def count(k):
    global OPS
    OPS+=1
    COUNT[k]+=1
    need(OPS<=CAP["dyadic_operations"],"bounded interval-operation cap")

def wide(*xs):
    global BITS
    BITS=max(BITS,*(abs(x).bit_length() for x in xs))
    need(BITS<=CAP["register_bits"],"bounded integer-register cap")

class I:
    __slots__=("lo","hi")
    def __init__(self,lo,hi):
        need(lo<=hi,"inconsistent exact interval")
        wide(lo,hi)
        self.lo,self.hi=lo,hi
    def sign(self):
        return int(self.lo>0)-int(self.hi<0)
    def avg(self,b):
        count("halve")
        lo,hi=self.lo+b.lo,self.hi+b.hi
        wide(lo,hi)
        return I(lo//2,-((-hi)//2))
    def div(self,n):
        need(n>0,"strict positive exact denominator")
        count("integer_divide")
        wide(n)
        return I(self.lo//n,-((-self.hi)//n))
    def meet(self,b):
        count("meet")
        return I(max(self.lo,b.lo),min(self.hi,b.hi))
    def choices(self):
        return tuple(s for s,may in ((-1,self.lo<0),(0,self.lo<=0<=self.hi),(1,self.hi>0)) if may)
    def enc(self):
        return [hex(self.lo),hex(self.hi)]

def read(v):
    need(isinstance(v,list) and len(v)==2 and all(isinstance(x,str) and len(x)<=1027
         and HEX.fullmatch(x) for x in v),"coefficient enclosure shape")
    count("read")
    return I(*(int(x,16) for x in v))

def auth(repo):
    data={}
    for path,h in PIN.items():
        with (repo/BASE/path).open("rb") as f:
            b=f.read(CAP["input_each_bytes"]+1)
        need(0<len(b)<=CAP["input_each_bytes"] and sha256(b).hexdigest()==h,"pinned bytes: "+path)
        if path==RECEIPT:
            data=json.loads(b)
    need(data["status"]=="COEFFICIENT_ENCLOSURES_ONLY" and data["endpoint_scale"]=="2^-768"
         and data["degree_proof_sha256"]==DEGREE_PROOF and data["checker_sha256"]==COEFFICIENT_CHECKER
         and data["resultant_separated_coefficient_indices"]==list(range(N+1)),
         "accepted ordered degree-fourteen coefficient receipt")
    a=[read(x) for x in data["resultant_t0_through_t14"]]
    need(len(a)==N+1 and all(x.sign()!=0 for x in a),"accepted coefficient signs")
    a[0]=a[0].meet(read(data["resultant_t0_independent_anchor"]))
    need(a[0].sign()!=0 and a[-1].sign()!=0,"T(0) or the exact degree-fourteen infinity end unseparated")
    return a

def direct_at(a,p,q):
    need(0<p<q<=(1<<CAP["depth"]),"strict interior dyadic endpoint shape")
    lo,hi=0,0
    for k,x in enumerate(a):
        count("direct_term")
        m=p**k*(q-p)**(N-k)
        z,w=x.lo*m,x.hi*m
        lo,hi=lo+z,hi+w
        wide(m,z,w,lo,hi)
    return I(lo,hi).div(q**N)

def split(b):
    row=b
    left,right=[row[0]],[row[-1]]
    for _ in range(N):
        row=[x.avg(y) for x,y in zip(row[:-1],row[1:],strict=True)]
        left.append(row[0])
        right.append(row[-1])
    return left,list(reversed(right))

def max_variation(b):
    # DP over all coefficient signs compatible with the intervals; zero
    # deletes this coefficient without changing the preceding nonzero sign.
    d={0:0}
    for v in b:
        nxt={}
        for k,m in d.items():
            for s in v.choices():
                j=s or k
                val=m+int(s!=0 and k!=0 and s!=k)
                nxt[j]=max(nxt.get(j,-1),val)
        d=nxt
    return max(d.values())

def ratio(n,d):
    if d==0:
        need(n>0,"undefined boundary")
        return None  # only the u=1 positive infinity endpoint uses None
    need(n>=0 and d>0,"invalid finite nonnegative scale")
    a=gcd(n,d)
    return [n//a,d//a]

def node_record(j,d,b,v,higher,parity):
    q=1<<d
    return {"index":j,"depth":d,"u_endpoints":[ratio(j,q),ratio(j+1,q)],
            "t_endpoints":[ratio(j,q-j),ratio(j+1,q-j-1)],
            "strict_T_endpoint_signs":[b[0].sign(),b[-1].sign()],
            "T_endpoint_enclosures":[b[0].enc(),b[-1].enc()],
            "max_descartes_variation":v,"root_multiplicity_upper":higher,
            "root_multiplicity_lower":parity}

def cover(a):
    bern=[x.div(comb(N,k)) for k,x in enumerate(a)]
    need(bern[0].sign()==a[0].sign() and bern[-1].sign()==a[-1].sign(),
         "projective endpoint signs")
    initial=max_variation(bern)
    todo=deque([(0,0,bern)])
    visited,created,attempts=0,1,0
    leaves=[]
    while todo:
        j,d,b=todo.popleft()
        visited+=1
        need(visited<=created<=CAP["cells"] and d<=CAP["depth"],"bounded dyadic cell frontier")
        s0,s1=b[0].sign(),b[-1].sign()
        need(s0!=0 and s1!=0,"unlicensed leaf boundary")
        v=max_variation(b)
        parity=int(s0!=s1)
        upper=v-((v-parity)%2)
        need(upper>=parity,"Descartes bound inconsistent with strict boundary signs")
        if upper==0:
            z=node_record(j,d,b,v,upper,parity)
            leaves.append(dict(z,status="NO_PROJECTED_ROOT_IN_OPEN_CELL"))
            continue
        q=1<<d
        if upper==1 and parity==1 and j>0 and j+1<q:
            z=node_record(j,d,b,v,upper,parity)
            leaves.append(dict(z,status="ONE_SIMPLE_PROJECTED_ROOT_FINITE_POSITIVE_BRACKET"))
            continue
        if d==CAP["depth"] or created+2>CAP["cells"]:
            z=node_record(j,d,b,v,upper,parity)
            leaves.append(dict(z,status="UNRESOLVED",reason="DEPTH_CAP" if d==CAP["depth"] else "CELL_CAP"))
            continue

        attempts+=1
        l,r=split(b)
        p,qmid=2*j+1,2*q
        mid=l[-1].meet(r[0]).meet(direct_at(a,p,qmid))
        if mid.sign()==0:
            # No cut at a possibly vanishing split point. Its entire open
            # parent remains unresolved, including the midpoint.
            z=node_record(j,d,b,v,upper,parity)
            leaves.append(dict(z,status="UNRESOLVED",reason="MIDPOINT_SIGN_UNSEPARATED",
                               midpoint_u=ratio(p,qmid),midpoint_enclosure=mid.enc()))
            continue
        l[-1]=r[0]=mid
        created+=2
        todo.append((2*j,d+1,l))
        todo.append((2*j+1,d+1,r))

    grid=1<<CAP["depth"]
    leaves.sort(key=lambda z:z["index"]<<(CAP["depth"]-z["depth"]))
    right=0
    for z in leaves:
        j,d=z["index"],z["depth"]
        l=j<<(CAP["depth"]-d)
        r=(j+1)<<(CAP["depth"]-d)
        need(l==right and l<r,"dyadic cover missing or overlapping")
        right=r
    need(right==grid and visited==created and 2*len(leaves)==created+1,"incomplete dyadic cover")
    free=[z for z in leaves if z["status"]=="NO_PROJECTED_ROOT_IN_OPEN_CELL"]
    roots=[z for z in leaves if z["status"]=="ONE_SIMPLE_PROJECTED_ROOT_FINITE_POSITIVE_BRACKET"]
    open_=[z for z in leaves if z["status"]=="UNRESOLVED"]
    lo=sum(z["root_multiplicity_lower"] for z in leaves)
    hi=min(initial,sum(z["root_multiplicity_upper"] for z in leaves))
    need(lo<=hi and len(roots)<=lo,"inconsistent global count bounds")
    if not open_:
        need(lo==hi==len(roots),"inconsistent complete cover count")
    return {"status":"PARTIAL_PROJECTED_POSITIVE_COVER" if open_ else "COMPLETE_PROJECTED_POSITIVE_COVER",
            "initial_coefficient_variation":initial,"cells_generated":created,"cells_visited":visited,
            "split_attempts":attempts,"closed_dyadic_cover_verified_nonroot_boundaries":True,
            "projected_positive_root_count_with_multiplicity_bounds":[lo,hi],
            "accepted_finite_simple_brackets":roots,"unresolved_intervals":open_,"root_free_intervals":free,
            "exact_degree_guard":{"degree":N,"T_at_u0":a[0].enc(),"T_at_u1":a[-1].enc(),
                "T_u0_sign":a[0].sign(),"T_u1_sign":a[-1].sign()}}

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--repo",required=True,type=Path)
    args=p.parse_args()
    a=auth(args.repo)
    r=cover(a)
    r.update({"scope":"positive symmetric parameter t only, for the fixed raw18/19 eliminant",
              "not_claimed":"no support guards at a root, no original-order feasibility or tableau",
              "map":"u=t/(1+t), T(u)=(1-u)^14 R(u/(1-u)); None t upper means +infinity",
              "scale":"every hexadecimal interval endpoint is scaled by 2^-768",
              "inputs":PIN,"checker_sha256":sha256(Path(__file__).read_bytes()).hexdigest(),
              "caps":CAP,"counts":COUNT,"total_ops":OPS,"maximum_register_bits":BITS})
    out=json.dumps(r,sort_keys=True,separators=(",",":"))
    need(len(out)<=CAP["output_bytes"],"bounded receipt size")
    print(out)

if __name__=="__main__":
    main()
