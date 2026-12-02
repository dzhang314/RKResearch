module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Exact doubled-clock exception for fixed Lobatto scores -/
namespace RKResearch.Certified.Graded.FixedLobattoDoubling

variable {K : Type*} [Field K] [CharZero K]

def interiorQuintic (x : K) : K :=
  132*x^5-330*x^4+300*x^3-120*x^2+20*x-1

omit [CharZero K] in
theorem interiorQuintic_reflect (x : K) :
    interiorQuintic (1-x)= -interiorQuintic x := by unfold interiorQuintic; ring

/-- Exact rational Bézout, checked after multiplying by 917.
It works over every characteristic-zero field, even though no
assumption has been made that the quintic splits there. -/
theorem no_doubled_interior_pair {x : K}
    (h0 : interiorQuintic x=0) (h1 : interiorQuintic (2*x)=0) : False := by
  have e : (51870720*x^4-50899200*x^3+15469440*x^2-1512000*x+37376)*
      interiorQuintic x +
    (-1620960*x^4+3616800*x^3-2701920*x^2+727800*x-38293)*
      interiorQuintic (2*x)=(917:K) := by
    unfold interiorQuintic
    ring
  rw [h0,h1,mul_zero,mul_zero,zero_add] at e
  exact (by norm_num : (917:K)≠0) e.symm

/-- The larger nonzero member of a doubled pair of scored labels is
the reflected origin value one. The zero reflected value is not a
donor in this assertion. -/
theorem doubled_nonzero_fixed_score_ends_at_one {t u : K}
    (ht : t=1 ∨ interiorQuintic t=0)
    (hu : u=1 ∨ interiorQuintic u=0) (double : u=2*t) : u=1 := by
  rcases hu with u1|ud
  · exact u1
  rcases ht with t1|td
  · rw [t1,mul_one] at double
    rw [double] at ud
    norm_num [interiorQuintic] at ud
  rw [double] at ud
  exact (no_doubled_interior_pair td ud).elim

#print axioms interiorQuintic_reflect
#print axioms no_doubled_interior_pair
#print axioms doubled_nonzero_fixed_score_ends_at_one

end RKResearch.Certified.Graded.FixedLobattoDoubling
end
