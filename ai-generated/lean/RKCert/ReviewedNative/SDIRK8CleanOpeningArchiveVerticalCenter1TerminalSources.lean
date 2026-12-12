module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1OrdinaryPrimitives
public import RKCert.ReviewedNative.IntegerPolyPacking
import Mathlib.Tactic.Ring

@[expose] public section

/-! Short integral terminal sources for the actual center-one
ordinary H, E, and J words. These are formal Horner rows in the
diagonal, not small-prime coefficients. The physical reads are
needed only at source indices zero through four. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
open IntegralWord ArchiveQ0 IntegerPolyRootReplay IntegerPolyRootReplay.Packing

/-- E uses the signed bare head. The initial zero is the constant coefficient. -/
def centerOneTerminalHead (j : ℕ) : Expr :=
  .atom [0,(2:ℤ)*(mass (j+2):ℤ)]

/-- H adds the strict hop, hence the negative quadratic coefficient. -/
def centerOneTerminalHop (j : ℕ) : Expr :=
  .atom [0,(2:ℤ)*(mass (j+3):ℤ),-(2:ℤ)*(mass (j+2):ℤ)]

/-- J uses the signed shift quotient with its original scalar and cubic terms. -/
def centerOneTerminalShift (j : ℕ) : Expr :=
  .atom [-(2:ℤ)*(mass (j+4):ℤ),0,0,(2:ℤ)*(mass (j+1):ℤ)]

variable {R : Type*} [CommRing R]

theorem center_one_terminal_head_read (g : R) (j : ℕ) (budget : j≤4) :
    signedArchiveFlow g (1:R) [] j=Packing.read g (centerOneTerminalHead j) := by
  rw [center_one_head g j (Nat.le_trans budget (Nat.le_succ 4))]
  simp [centerOneTerminalHead,Packing.read,IntegerPolyRootReplay.eval]
  ring

theorem center_one_terminal_hop_read (g : R) (j : ℕ) (budget : j≤4) :
    signedArchiveFlow g (1:R) [none] j=Packing.read g (centerOneTerminalHop j) := by
  rw [center_one_hop g j budget]
  simp [centerOneTerminalHop,Packing.read,IntegerPolyRootReplay.eval]
  ring

theorem center_one_terminal_shift_read (g : R) :
    ∀j≤4,moment (verticalShiftQuot g (1:R) 1) j=
      Packing.read g (centerOneTerminalShift j) := by
  intro j _
  rw [center_one_shift]
  simp [centerOneTerminalShift,Packing.read,IntegerPolyRootReplay.eval]
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
