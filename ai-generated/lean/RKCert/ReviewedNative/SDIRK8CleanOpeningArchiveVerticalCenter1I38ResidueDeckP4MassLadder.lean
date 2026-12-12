module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueDeckMiddlePush
public import RKCert.ReviewedNative.ValuationTimeJetThreeSlotOps
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! Three right pushes from one factorial-mass ladder. No
clock-weight inverse is needed: the clock is a multiplication,
and the strict kernel is a signed difference of two rungs. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open IntegralWord ArchiveQ0 ArchiveQ0.ExteriorPencil MonicCoefficientModel

variable {R : Type*} [CommRing R]

def i38P4MassPush (p : Vectors R) (k : ℕ) : R :=
  dotFour p (fun j=>(mass (k+j.val+1):R))

theorem i38_p4_push_mass_ladder (g : R) (p : Vectors R) (s : MomentSlot) (i : Fin 4) :
    push (historicalKernel g s) p i=
      match s with
      | .mass=>i38P4MassPush p i.val
      | .clock=>((i.val+1:ℕ):R)*i38P4MassPush p (i.val+1)
      | .strict=>i38P4MassPush p (i.val+1)-g*i38P4MassPush p i.val := by
  cases s <;> simp [i38P4MassPush,historicalKernel,push,dotFour] <;> ring

variable {A : Type*} [CommRing A] [Nontrivial A]

private theorem i38_jet3_coeff_mul_nat (x : I38JetModel A 2) (n : ℕ) (j : Fin 3) :
    MonicCoefficientModel.coeff (x*(n:I38JetModel A 2)) j=
      MonicCoefficientModel.coeff x j*(n:A) := by
  have h (k : Fin 3) : MonicCoefficientModel.coeff (n:I38JetModel A 2) k=
      if k=0 then (n:A) else 0 := by
    change MonicCoefficientModel.coeff (constant (n:A) : I38JetModel A 2) k=_
    simp only [constant,coeff_ofCoeffs]
  rw [i38_jet3_coeff_mul]
  fin_cases j <;> simp [i38Jet3Convolution,h]

theorem i38_jet3_coeff_p4_mass (p : Vectors (I38JetModel A 2)) (n : ℕ) (j : Fin 3) :
    MonicCoefficientModel.coeff (i38P4MassPush p n) j=
      i38P4MassPush (fun i=>MonicCoefficientModel.coeff (p i) j) n := by
  simp only [i38P4MassPush,dotFour,i38_jet3_coeff_add,i38_jet3_coeff_mul_nat]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
