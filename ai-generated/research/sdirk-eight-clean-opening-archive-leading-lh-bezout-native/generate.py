"""Generate only the short L and blockwise H data from pinned public receipts."""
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

def generate(repo):
    def read(path,pin):
        raw=subprocess.check_output(["git","-C",str(repo),"show",f"{PARENT}:{BASE+path}"])
        assert sha256(raw).hexdigest()==pin,path
        a=json.loads(raw)
        assert (a["prime"],a["u"])==(1031,559)
        return a
    a,b=(read(*x) for x in INPUTS)
    l=a["S_V18"]
    h=b["raw_I3_V348_diagonal_coefficients"]
    assert len(l)==43 and l[0]==48 and l[-1]==79
    assert len(h)==523 and h[91]!=0 and not any(h[:91]) and h[-1]==485
    assert all(0<=v<1031 for v in l+h)
    def blocks(name, xs):
        return f"def {name} : List ZP := [\n"+",\n".join(
            "  "+str(xs[k:k+32]) for k in range(0,len(xs),32))+"\n]\n"
    return '''module

public import RKCert.ReviewedNative.IntegerPolyRootReplay

@[expose] public section

/-! The independent finite L,H receipts, in ascending
diagonal coefficient order, from the pinned full-H pilot.
The small blocks only control Horner recursion depth. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LeadingLHSection
open IntegerPolyRootReplay

'''+blocks("lBlocks",l)+"\n"+blocks("hBlocks",h)+'''
end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LeadingLHSection
'''

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo",type=Path,required=True)
    a=p.parse_args()
    print(generate(a.repo),end="")
