"""Generate bounded, disjoint four-point H certificates in one module."""
import argparse

NAMESPACE="RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LeadingLHSection"
STEM="SDIRK8CleanOpeningArchiveLeadingH"

def generate(start,count):
    assert start>=8 and start%4==0
    assert 1<=count<=32 and start+count<=578
    assert count%4==0 or start+count==578
    head=f'''module

public import RKCert.ReviewedNative.{STEM}Grid

@[expose] public section

/-! Exact four-point kernel checks against the actual supplied-q
leading incidence, for diagonal residues {start} through {start+count-1}.
No other samples or interpolation conclusion are included. -/
namespace {NAMESPACE}

'''
    proofs=[]
    for i in range(start,start+count,4):
        n=min(4,start+count-i)
        proofs.append(f"set_option maxRecDepth 2048 in\ntheorem h_chunk_{i:03d} : hChunk {i} {n}=true := by decide\n\n")
    return head+"".join(proofs)+f"end {NAMESPACE}\n"

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--start",type=int,required=True)
    p.add_argument("--count",type=int,required=True)
    a=p.parse_args()
    print(generate(a.start,a.count),end="")
