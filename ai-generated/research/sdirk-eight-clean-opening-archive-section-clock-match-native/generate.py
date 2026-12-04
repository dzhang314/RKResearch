"""Rebuild only the fixed-g integer carry from pinned public tensor inputs."""
import ast
import hashlib
import json
import math
from pathlib import Path
import subprocess
import sys

m=Path(sys.argv[1]).resolve()
ref="95b589e0d1916051161e664ec30c72cb7690b161"
def blob(p): return subprocess.check_output(["git","-C",str(m),"show",f"{ref}:{p}"])
def digest(b): return hashlib.sha256(b).hexdigest()
data=blob("ai-generated/research/sdirk-eight-clean-opening-g1-exact-section/section.json")
assert digest(data)=="2c251248ea34be91b9c6a19a13a2aa2f6ed568e96808b83922b3cedb47d2e641"
receipt=json.loads(data); assert (receipt["prime"],receipt["u"],receipt["g"])==(1031,559,1)
s=receipt["tensor_V_coefficients"]
z=[0]*19
norm=0
for i in range(19):
    name=f"ai-generated/lean/RKCert/ReviewedNative/SDIRK8ValuationClockP{i:02d}.lean"
    txt=blob(name)
    assert digest(txt)==receipt["sources_sha256"][name]
    co=ast.literal_eval(txt.decode().split(":=",1)[1].rsplit("end ",1)[0].strip())
    for j,row in enumerate(co):
        k=sum(row)
        norm+=abs(k)*559**i*560**j
        for v in range(j+1):
            z[i+v]+=k*math.comb(j,v)*559**(i+j-v)
assert [v%1031 for v in z]==s
carry=[(a-b)//1031 for a,b in zip(z,s)]
raw=(json.dumps(carry,separators=(",",":"))+"\n").encode()
assert digest(raw)=="19310754b3800df675d3571772773dbf6610f929a4d417e09be8445e0e6d2997"
bound=norm+sum(s)+1031*sum(map(abs,carry))
assert bound==423390052266614723334230723834428195362740792587370390764024370904282577572220466
base=1<<268
assert bound<base
print("""module

public import RKCert.ReviewedNative.IntegerFixedFirstCircuit
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveSectionMap
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveSectionBezout

@[expose] public section

/-! Match the actual clock polynomial to the independently
checked S receipt at g=1, U=559. The omitted-row incidence
remains a separate proof obligation. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.G1Tensor
open IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker
open RegularClock RegularClock.KroneckerSource Polynomial G1Receipt

def clockCircuit : Circuit :=
  tensorC (.add (intC 559) .y) (.mul (intC 559) .y) SymmetricSource.coefficients

def clockExpr : Packing.Expr := fixedFirst 1 clockCircuit
""")
print(f"def clockCarry : ZP :=\n  {carry}\n")
print(f"def clockBase : ℕ := {base}\n")
print("""def receiptExpr : Packing.Expr :=
  .plus (.atom sBlocks.flatten) (.coeff 1031 (.atom clockCarry))

set_option maxRecDepth 2048 in
/-- One exact bounded univariate match, with no bivariate
coefficients expanded. -/
theorem clock_section_check : Packing.equalCheck clockBase clockExpr receiptExpr=true := by decide

theorem archive_opposite_S_eq_receipt :
    archiveOppositeS (1:ZMod 1031) 559=receiptS := by
  let x : (ZMod 1031)[X] := X
  have check := Packing.eq_of_packed x clock_section_check
  have uadd : value (1:(ZMod 1031)[X]) x (.add (intC 559) .y)=559+x := by
    change value 1 x (intC 559)+x=_
    simp only [intC_value,Int.cast_ofNat]
  have umul : value (1:(ZMod 1031)[X]) x (.mul (intC 559) .y)=559*x := by
    change value 1 x (intC 559)*x=_
    simp only [intC_value,Int.cast_ofNat]
  have lhs : Packing.read x clockExpr=archiveOppositeS (1:ZMod 1031) 559 := by
    rw [clockExpr,clockCircuit,fixedFirst_value]
    simp only [Int.cast_one,tensorC_value,uadd,umul,archiveOppositeS,C_1,C_ofNat,x]
  have p0 : (1031:(ZMod 1031)[X])=0 := by
    calc
      _ = C (1031:ZMod 1031) := by rw [map_ofNat]
      _ = 0 := by rw [show (1031:ZMod 1031)=0 by decide,map_zero]
  have rhs : Packing.read x receiptExpr=receiptS := by
    simp only [receiptExpr,Packing.read,Int.cast_ofNat,p0,zero_mul,add_zero,receiptS,x]
  exact lhs.symm.trans (check.trans rhs)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.G1Tensor""")
