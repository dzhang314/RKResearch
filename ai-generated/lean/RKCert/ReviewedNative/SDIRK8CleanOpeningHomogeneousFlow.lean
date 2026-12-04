module

public import RKCert.ReviewedNative.GradedIntegralWord
import Mathlib.Tactic.Ring

@[expose] public section

/-! A literal clock mark with numerator n and scale d contributes
d times the ordinary mark whenever n=d*c. Keep that factor even
when it is zero. This concerns only the scalar word calculation. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open IntegralWord SmallProjectiveCubicCut

theorem homogeneous_clock_prefix {R : Type*} [CommRing R] (g : R)
    (w : List (R×Pair R)) (tail : List (Option (Pair R))) (j : ℕ)
    (actual : ∀ p∈w,p.2.x=p.2.z*p.1) :
    flow g ((w.map fun p=>some p.2)++tail) j =
      (w.map fun p=>p.2.z).prod *
        flow g ((w.map fun p=>some ⟨p.1,1⟩)++tail) j := by
  induction w generalizing j with
  | nil => simp only [List.map_nil,List.nil_append,List.prod_nil,one_mul]
  | cons p rest ih =>
    have lead : p.2.x=p.2.z*p.1 := actual p (by simp)
    have remaining : ∀ q∈rest,q.2.x=q.2.z*q.1 := fun q h=>actual q (List.mem_cons.mpr (Or.inr h))
    have h₀:=ih j remaining
    have h₁:=ih (j+1) remaining
    simp only [List.map_cons,List.cons_append,List.prod_cons,flow,mul_one]
    rw [lead,h₀,h₁]
    ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
