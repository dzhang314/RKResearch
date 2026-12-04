module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningHomogeneousFlow
public import RKCert.ReviewedNative.SDIRK8CleanOpeningSignedWords
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

@[expose] public section

/-! The reflected two-term accelerator written as a denominator-free
integer word. Its three divided-monomial coefficients are the exact
signed head of the clean-opening incidence calculation. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open IntegralWord SmallProjectiveCubicCut ShiftedWords

def signedArchiveFlow {R : Type*} [CommRing R] (g v : R)
    (w : List (Option (Pair R))) (j : ℕ) :=
  (-2*(3*v-2))*flow g (w++[some ⟨1-g-g*v,1⟩,none]) j-
    (2*(4*v-(1+2*v-v^2)*(2-v)))*flow g (w++[none,none]) j

/-- Only two consecutive factorial identities are needed. No rational
coefficient reconstruction or restriction on g, v is used. -/
theorem signed_archive_head_basis {R : Type*} [CommRing R] (g v : R) (j : ℕ)
    (budget : j+2≤7) :
    signedArchiveFlow g v [] j =
      2*g^2*v^2*(v-1)*(mass (j+1):R)-
      2*g*v*(2*v-1)*(v-2)*(mass (j+2):R)+
      2*(v-1)^2*(v-2)*(mass (j+3):R) := by
  have h₁ : (mass (j+1):R)=((j:R)+1+1)*(mass (j+2):R):=by
    have eq:=congrArg (fun n : ℕ=>(n:R)) (mass_step (j:=j+1) (by omega))
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] using eq
  have h₂ : (mass (j+2):R)=((j:R)+2+1)*(mass (j+3):R):=by
    have eq:=congrArg (fun n : ℕ=>(n:R)) (mass_step (j:=j+2) budget)
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] using eq
  simp only [signedArchiveFlow,List.nil_append,flow,mul_one,Nat.cast_add,Nat.cast_one]
  linear_combination (-2*(3*v-2))*(g*h₁-h₂)

/-- What the integer head means over the original coefficient field.
The scaling agrees before specializing any polynomial or reading any
homogeneous clock pair. -/
theorem signed_archive_flow_pays {K : Type*} [Field K] [CharZero K] (g v : K)
    (w : List (Option K)) (budget : w.length≤5) :
    g^3*signedArchiveFlow g v (w.map affine) 0=
      (80640:K)*signedRawProfile g (g*v) (w.map (markCode g)) := by
  have budgetMark : 0+(w++[some (1-g-g*v),none]).length≤7:=by
    simp only [Nat.zero_add,List.length_append,List.length_cons,List.length_nil]
    omega
  have budgetHop : 0+(w++[none,none]).length≤7:=by
    simp only [Nat.zero_add,List.length_append,List.length_cons,List.length_nil]
    omega
  have m0 : mass 0=40320:=by decide
  have m : flow g (w.map affine++[some ⟨1-g-g*v,1⟩,none]) 0=
      (40320:K)*model (w.map (markCode g)++DepthEight.Accelerated.dualMark g (g*v)) 1:=by
    simpa only [List.map_append,List.map_cons,List.map_nil,affine,markCode,DepthEight.Accelerated.dualMark,
      m0,Nat.cast_ofNat] using flow_pays g (w++[some (1-g-g*v),none]) 0 budgetMark
  have n : flow g (w.map affine++[none,none]) 0=
      (40320:K)*model (w.map (markCode g)++DepthEight.Accelerated.twiceHop g) 1:=by
    simpa only [List.map_append,List.map_cons,List.map_nil,affine,markCode,DepthEight.Accelerated.twiceHop,
      m0,Nat.cast_ofNat] using flow_pays g (w++[none,none]) 0 budgetHop
  unfold signedArchiveFlow signedRawProfile
  rw [m,n]
  unfold DepthEight.Accelerated.slope CubicReads.feedCoefficient
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
