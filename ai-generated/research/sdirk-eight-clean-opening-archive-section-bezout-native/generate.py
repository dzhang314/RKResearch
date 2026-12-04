"""Emit the tiny Lean gate from the independently verified g=1 section."""
from hashlib import sha256
import json
from pathlib import Path
import sys

data=Path(sys.argv[1]).read_bytes()
assert sha256(data).hexdigest()=="2c251248ea34be91b9c6a19a13a2aa2f6ed568e96808b83922b3cedb47d2e641"
r=json.loads(data)
assert (r["prime"],r["u"],r["g"],r["incidence_omitted_row"])==(1031,559,1,3)
s,n,a,b=map(r.__getitem__,("tensor_V_coefficients","doubled_incidence_V_coefficients",
    "bezout_tensor_multiplier","bezout_incidence_multiplier"))
assert list(map(len,(s,n,a,b)))==[19,253,252,18]
assert (s[-1],n[-1])==(405,585)
assert all(0<=x<1031 for li in (s,n,a,b) for x in li)
v=[0]*270
for f,g in [(a,s),(b,n)]:
    for i,x in enumerate(f):
        for j,y in enumerate(g):
            v[i+j]+=x*y
v[0]-=1
assert all(x%1031==0 for x in v)
q=[x//1031 for x in v]
bound=sum(a)*sum(s)+sum(b)*sum(n)+1031*sum(map(abs,q))+1
assert bound==5458431550 < 2**33 and max(q)==13573

def blocks(name,nums):
    bs=[str(nums[i:i+32]) for i in range(0,len(nums),32)]
    return f"def {name} : List ZP :=\n  ["+",\n   ".join(bs)+"]"

print("""module

public import RKCert.ReviewedNative.IntegerChunkedBezout
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.Coprime.Basic

@[expose] public section

/-! The independent univariate receipt at (g,U)=(1,559) over
ZMod 1031. This module checks the indicated coefficient lists;
it does not identify either list with the original equation. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.G1Receipt
open IntegerPolyRootReplay Polynomial

def packedBase : ℕ := 8589934592
""")
for name,array in zip(("sBlocks","i3Blocks","aBlocks","bBlocks","carryBlocks"),(s,n,a,b,q)):
    print(blocks(name,array),end="\n\n")
print("""/-- A no-carry check of the two products and their integer
carry polynomial. The kernel checks the exact L1 bound too. -/
theorem receipt_check :
    Chunked.check packedBase 1031 aBlocks sBlocks bBlocks i3Blocks carryBlocks=true := by decide

theorem receipt_integer_bezout {R : Type*} [CommRing R] (x : R) :
    eval aBlocks.flatten x*eval sBlocks.flatten x+
      eval bBlocks.flatten x*eval i3Blocks.flatten x=1031*eval carryBlocks.flatten x+1 := by
  simpa only [Int.cast_ofNat] using Chunked.correct x receipt_check

noncomputable def receiptS : (ZMod 1031)[X] := eval sBlocks.flatten (X:(ZMod 1031)[X])
noncomputable def receiptI3 : (ZMod 1031)[X] := eval i3Blocks.flatten (X:(ZMod 1031)[X])

/-- Coprimality of the exact receipt lists over the residue ring.
Transport to the original section is a separate theorem. -/
theorem receipt_coprime : IsCoprime receiptS receiptI3 := by
  let x : (ZMod 1031)[X] := X
  refine ⟨eval aBlocks.flatten x,eval bBlocks.flatten x,?_⟩
  have e:=receipt_integer_bezout x
  have p0 : (1031:(ZMod 1031)[X])=0 := by
    calc
      _ = C (1031:ZMod 1031) := by rw [map_ofNat]
      _ = 0 := by rw [show (1031:ZMod 1031)=0 by decide,map_zero]
  rw [p0,zero_mul,zero_add] at e
  simpa only [receiptS,receiptI3,x] using e

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.G1Receipt""")
