"""Regenerate full diagonal LH Bezout witnesses; reuse the existing L/H data."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess

PARENT = "7892cd1665b24728745f9cf94c738708838fff56"
BASE = "ai-generated/research/"
INPUTS = (
    ("sdirk-eight-clean-opening-archive-opposite-leading-pilot/receipt.json",
     "08f57456eb14636428c05e9800341528b2519bbd0d85daf7a0e15af6505b210d"),
    ("sdirk-eight-clean-opening-archive-opposite-full-leading-pilot/receipt.json",
     "8e6abbad289fb37992e2987ab2dedc45593dcdaf6e307740bf5db72d35dee17e"),
)
MOD=1031
RADIX=1<<36

def trim(a):
    a=list(a)
    while a and not a[-1]:
        a.pop()
    return a

def convolve(a,b):
    q=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            q[i+j]+=x*y
    return q

def add(a,b,sign=1):
    return [(a[i] if i<len(a) else 0)+sign*(b[i] if i<len(b) else 0)
            for i in range(max(len(a),len(b)))]

def reduce(a):
    return trim(v%MOD for v in a)

def divide(a,b):
    r=list(a)
    q=[0]*(len(a)-len(b)+1)
    inv=pow(b[-1],-1,MOD)
    for i in range(len(q)-1,-1,-1):
        v=r[i+len(b)-1]*inv%MOD
        q[i]=v
        for j,x in enumerate(b):
            r[i+j]=(r[i+j]-v*x)%MOD
        assert r[i+len(b)-1]==0
    return trim(q),trim(r)

def fingerprint(a):
    return sha256(json.dumps(a,separators=(",",":")).encode()).hexdigest()

def generate(repo):
    def read(path,pin):
        raw=subprocess.check_output(["git","-C",str(repo),"show",f"{PARENT}:{BASE+path}"])
        assert sha256(raw).hexdigest()==pin,path
        a=json.loads(raw)
        assert (a["prime"],a["u"])==(MOD,559)
        return a
    old,full=(read(*x) for x in INPUTS)
    l=old["S_V18"]
    h=full["raw_I3_V348_diagonal_coefficients"]
    a0,b=old["bezout_S"],old["bezout_raw_I3_remainder"]
    quotient,remainder=divide(h,l)
    assert remainder==old["raw_I3_V348_mod_S_V18"]
    assert fingerprint(quotient)==full["quotient_sha256"]
    assert len(quotient)-1==full["quotient_by_previous_S_V18_degree"]
    assert reduce(add(convolve(a0,l),convolve(b,remainder)))==[1]
    a=reduce(add(a0,convolve(b,quotient),-1))
    assert fingerprint(a)==full["full_bezout_A_sha256"]
    assert fingerprint(b)==full["full_bezout_B_sha256"]
    carry=add(add(convolve(a,l),convolve(b,h)),[1],-1)
    assert all(x%MOD==0 for x in carry)
    carry=[x//MOD for x in carry]
    norm=lambda q:sum(map(abs,q))
    bound=norm(a)*norm(l)+norm(b)*norm(h)+MOD*norm(carry)+1
    assert [len(x) for x in (l,h,a,b,carry)]==[43,523,522,42,564]
    assert bound==21427085360<RADIX
    def blocks(name,xs):
        return f"def {name} : List ZP := [\n"+",\n".join(
            "  "+str(xs[i:i+32]) for i in range(0,len(xs),32))+"\n]\n"
    head='''module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveLeadingLHData

@[expose] public section

/-! Full L,H Bezout multipliers and the integer 1031-carry.
Generated from the pinned public receipts without copying L or H.
The exact integer L1 packing bound is 21,427,085,360 < 2^36. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LeadingLHSection
open IntegerPolyRootReplay

def lhBase : ℕ := 2^36

'''
    return head+blocks("aBlocks",a)+"\n"+blocks("bBlocks",b)+"\n"+blocks("carryBlocks",carry)+'''
end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LeadingLHSection
'''

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo",type=Path,required=True)
    a=p.parse_args()
    print(generate(a.repo),end="")
