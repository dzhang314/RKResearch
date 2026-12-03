module

public import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.ThreeCoordinateKernel

@[ext] structure Triple (K : Type*) where
  a : K
  b : K
  c : K

variable {K : Type*} [Field K]
def dot (s p : Triple K) := s.a*p.a+s.b*p.b+s.c*p.c
def cross (r s : Triple K) : Triple K :=
  ⟨r.b*s.c-r.c*s.b,r.c*s.a-r.a*s.c,r.a*s.b-r.b*s.a⟩
def dilation (z : K) (p : Triple K) : Triple K := ⟨z*p.a,z*p.b,z*p.c⟩
def Live (p : Triple K) := p.a≠0 ∨ p.b≠0 ∨ p.c≠0

theorem dot_dilation (s p : Triple K) (z : K) : dot s (dilation z p)=z*dot s p := by
  unfold dot dilation
  ring

/-- No rank or nonzero-minor assumption on the two rows. The
proportionality factor is allowed to vanish. -/
theorem cross_line (r s p : Triple K) (lv : Live p) (hr : dot r p=0) (hs : dot s p=0) :
    ∃ z : K,cross r s=dilation z p := by
  let v:=cross r s
  unfold dot at hr hs
  have ab : p.a*v.b=p.b*v.a:=by
    dsimp only [v,cross]
    linear_combination r.c*hs-s.c*hr
  have ac : p.a*v.c=p.c*v.a:=by
    dsimp only [v,cross]
    linear_combination s.b*hr-r.b*hs
  have bc : p.b*v.c=p.c*v.b:=by
    dsimp only [v,cross]
    linear_combination r.a*hs-s.a*hr
  rcases lv with ha|hb|hc
  · refine ⟨v.a/p.a,?_⟩
    apply Triple.ext
    · exact (div_mul_cancel₀ v.a ha).symm
    · change v.b=v.a/p.a*p.b
      rw [div_mul_eq_mul_div,eq_div_iff ha]
      linear_combination ab
    · change v.c=v.a/p.a*p.c
      rw [div_mul_eq_mul_div,eq_div_iff ha]
      linear_combination ac
  · refine ⟨v.b/p.b,?_⟩
    apply Triple.ext
    · change v.a=v.b/p.b*p.a
      rw [div_mul_eq_mul_div,eq_div_iff hb]
      linear_combination -ab
    · exact (div_mul_cancel₀ v.b hb).symm
    · change v.c=v.b/p.b*p.c
      rw [div_mul_eq_mul_div,eq_div_iff hb]
      linear_combination bc
  · refine ⟨v.c/p.c,?_⟩
    apply Triple.ext
    · change v.a=v.c/p.c*p.a
      rw [div_mul_eq_mul_div,eq_div_iff hc]
      linear_combination -ac
    · change v.b=v.c/p.c*p.b
      rw [div_mul_eq_mul_div,eq_div_iff hc]
      linear_combination -bc
    · exact (div_mul_cancel₀ v.c hc).symm

end RKResearch.Certified.ThreeCoordinateKernel
