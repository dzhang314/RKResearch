"""Generate the four short diagonal cofactor receipts from pinned public data."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess

PIN = "7892cd1665b24728745f9cf94c738708838fff56"
PATH = "ai-generated/research/sdirk-eight-clean-opening-archive-opposite-full-leading-pilot/receipt.json"
SHA = "8e6abbad289fb37992e2987ab2dedc45593dcdaf6e307740bf5db72d35dee17e"


def generate(repo):
    raw = subprocess.check_output(["git", "-C", str(repo), "show", f"{PIN}:{PATH}"])
    assert sha256(raw).hexdigest() == SHA
    a = json.loads(raw)
    assert (a["prime"], a["u"]) == (1031,559)
    q = a["raw_cofactor_V18_diagonal_coefficients"]
    assert [len(p) for p in q] == [28,29,29,30]
    assert all(0 <= c < 1031 for p in q for c in p)
    head = '''module

public import RKCert.ReviewedNative.IntegerPolyRootReplay

@[expose] public section

/-! Short one-variable top-cofactor receipt, generated from the
pinned public full-H arithmetic pilot. Its equality to the actual
leading cofactor still needs the native interpolation. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LeadingQSection
open IntegerPolyRootReplay

def qCoeffs : Fin 4→ZP
'''
    rows = [f"  | {i if i<3 else '_'}=>{p}" for i,p in enumerate(q)]
    return head + "\n".join(rows) + "\n\nend RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LeadingQSection\n"


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo",type=Path,required=True)
    a=p.parse_args()
    print(generate(a.repo),end="")
