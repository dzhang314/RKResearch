"""Regenerate the whole degree-70 certificate data from its exact witness."""
import argparse
from hashlib import sha256
import json
from pathlib import Path

p=argparse.ArgumentParser(description=__doc__)
p.add_argument("json",type=Path)
p.add_argument("output",type=Path)
a=p.parse_args()
b=a.json.read_bytes()
assert sha256(b).hexdigest()=="5dd0a0517d36fb21446b2e869a9b3877bf8d0439a228b9b853e2a8a046d1b02e"
d=json.loads(b)
assert d["prime"]==1213
diagonal, lead = d["modulus"], d["carrier_leading_inverse"]
M, I = d["carrier_monic"], d["direct_native_trace_inverse"]
assert diagonal[-1]==348 and 122*348%1213==1 and len(diagonal)==71
H=[122*c%1213 for c in diagonal]
assert H[-1]==1 and len(M)==7 and M[-1]==[1] and 0<len(I)<=6

def col(z):
    assert all(0<=x<65536 for x in z)
    if len(z)<=8:
        return "["+",".join(map(str,z))+"]"
    w=sum(x<<(16*i) for i,x in enumerate(z))
    assert [(w>>(16*i))&65535 for i in range(len(z))]==z
    return f"unpackResidue 65536 0 {len(z)} 0x{w:x}"
def tensor(z):
    return "["+",\n  ".join(map(col,z))+"]"

s=f"""module

public import RKCert.ReviewedNative.SDIRK8NegativeFibrePayment

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic

open IntegerPolyRootReplay BivariateResidue NativePencilProjection

/-- Decode fixed-width receipt coefficients; the polynomial checks
interpret these lists directly and do not rely on the external generator. -/
def unpackResidue (base : ℕ) (offset : ℤ) : ℕ→ℕ→ZP
  | 0,_=>[]
  | n+1,v=>(Int.ofNat (v%base)-offset)::unpackResidue base offset n (v/base)

def wholeDiagonalData : ZP := {col(H)}
def wholeLeadInverse : ZP := {col(lead)}
def wholeCarrierMonic : Tensor := {tensor(M)}
def wholeTraceInverse : Tensor := {tensor(I)}

def wholeNegativeFibre : FibreInverseData :=
  ⟨wholeDiagonalData,70,wholeLeadInverse,wholeCarrierMonic,wholeTraceInverse⟩

def wholeNegativeModuli : Moduli :=
  ⟨1213,wholeDiagonalData,70,wholeCarrierMonic,6⟩

/-- Only this inverse equality in the residue algebra is needed by the
fixed resultant transfer. The actual coefficient field is not reduced. -/
def WholeNegativePayment : Prop :=
  ∀ {{R : Type}} [CommRing R] [Nontrivial R] (z t : R)
    (_ : RootCondition wholeNegativeModuli z t),
    evaluate z t wholeTraceInverse*Kronecker.value z t negativeTraceC=1

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic
"""
assert not a.output.exists()
a.output.write_text(s)
print(sha256(a.output.read_bytes()).hexdigest())
