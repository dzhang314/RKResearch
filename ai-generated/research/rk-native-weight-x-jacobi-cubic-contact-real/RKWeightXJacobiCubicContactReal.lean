module

public import RKWeightXJacobiCubicContactTape
public import RKWeightXJacobiRealRoots

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! # The cubic first primitive does not vanish at a real weight-X Jacobi-five root -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open Polynomial GaussIntervals

noncomputable section

private theorem box_holds {i : Fin 5} {x : ℝ}
    (lo : realWeightXJacobiLo i<x) (hi : x<realWeightXJacobiHi i) :
    Holds (weightXJacobiBracket i.val) x := by
  have dp : 0<((weightXJacobiBracket i.val).den:ℝ) := by norm_num [weightXJacobiBracket,D]
  refine ⟨dp,?_,?_⟩
  · change ((weightXJacobiBracket i.val).lo:ℝ)/((weightXJacobiBracket i.val).den:ℝ)<x at lo
    simpa only [mul_comm] using ((div_lt_iff₀ dp).mp lo).le
  · change x<((weightXJacobiBracket i.val).hi:ℝ)/((weightXJacobiBracket i.val).den:ℝ) at hi
    simpa only [mul_comm] using ((lt_div_iff₀ dp).mp hi).le

private theorem cubic_contact_certificate (j a b c : Fin 5) :
    intervalExcludesZero (weightXCubicMomentTape j.val a.val b.val c.val)=true := by
  have all : weightXCubicTargetCheck j.val := by
    fin_cases j
    · exact weight_x_cubic_contact_0
    · exact weight_x_cubic_contact_1
    · exact weight_x_cubic_contact_2
    · exact weight_x_cubic_contact_3
    · exact weight_x_cubic_contact_4
  have ha := List.all_eq_true.mp all a.val (List.mem_range.mpr a.isLt)
  have hb := List.all_eq_true.mp ha b.val (List.mem_range.mpr b.isLt)
  exact List.all_eq_true.mp hb c.val (List.mem_range.mpr c.isLt)

private def normalizedCubicContact (a b c x : ℝ) : ℝ :=
  (-(30*((a*b)*c))+20*((a*b+a*c+b*c)*x))+
    (-(15*((a+b+c)*(x*x)))+12*((x*x)*x))

private theorem cubic_tape_holds {a b c x : ℝ} {A B C T : I}
    (ha : Holds A a) (hb : Holds B b) (hc : Holds C c) (hx : Holds T x) :
    Holds (weightXCubicMomentAt A B C T) (normalizedCubicContact a b c x) := by
  have x2 := mul_holds hx hx
  have h :=
    add_holds (add_holds (neg_holds (mul_holds (point_holds 30) (mul_holds (mul_holds ha hb) hc)))
      (mul_holds (point_holds 20)
        (mul_holds (add_holds (add_holds (mul_holds ha hb) (mul_holds ha hc)) (mul_holds hb hc)) hx)))
      (add_holds (neg_holds (mul_holds (point_holds 15) (mul_holds (add_holds (add_holds ha hb) hc) x2)))
        (mul_holds (point_holds 12) (mul_holds x2 hx)))
  simpa only [weightXCubicMomentAt, normalizedCubicContact,Int.cast_ofNat] using h

private theorem cubic_contact_primitive_normalization (a b c x : ℝ) :
    60*(primitive (X*((X-C a)*(X-C b)*(X-C c)))).eval x=x^2*normalizedCubicContact a b c x := by
  have poly : X*((X-C a)*(X-C b)*(X-C c))=
      monomial 1 (-(a*b*c))+monomial 2 (a*b+a*c+b*c)-
        monomial 3 (a+b+c)+monomial 4 1 := by
    simp only [←C_mul_X_pow_eq_monomial,map_mul,map_add,map_neg,map_one,pow_one,one_mul]
    ring
  rw [poly,map_add,map_sub,map_add,eval_add,eval_sub,eval_add]
  norm_num [primitive_monomial,eval_monomial,normalizedCubicContact] <;> ring

/-- All four clocks are actual roots of the same weight-X Jacobi
quintic. The three factors need not be assumed distinct. -/
theorem real_weight_x_jacobi_cubic_first_primitive_ne_zero {a b c x : ℝ}
    (ha : (weightXJacobiFive ℝ).eval a=0) (hb : (weightXJacobiFive ℝ).eval b=0)
    (hc : (weightXJacobiFive ℝ).eval c=0) (hx : (weightXJacobiFive ℝ).eval x=0) :
    (primitive (X*((X-C a)*(X-C b)*(X-C c)))).eval x≠0 := by
  have xn : x≠0 := by intro h; rw [h,weight_x_jacobi_five_eval] at hx; norm_num at hx
  obtain ⟨z,_,boxes,roots⟩ := real_weight_x_jacobi_five_exact_boxes
  obtain ⟨ia,rfl⟩ := (roots a).mp ha
  obtain ⟨ib,rfl⟩ := (roots b).mp hb
  obtain ⟨ic,rfl⟩ := (roots c).mp hc
  obtain ⟨ix,rfl⟩ := (roots x).mp hx
  have box (i : Fin 5) : Holds (weightXJacobiBracket i.val) (z i) :=
    box_holds (boxes i).1 (boxes i).2.1
  let Q := normalizedCubicContact (z ia) (z ib) (z ic) (z ix)
  let I := weightXCubicMomentTape ix.val ia.val ib.val ic.val
  have enclosure : Holds I Q :=
    cubic_tape_holds (box ia) (box ib) (box ic) (box ix)
  have separated : 0<I.lo ∨ I.hi<0 := of_decide_eq_true (cubic_contact_certificate ix ia ib ic)
  have nonzero : Q≠0 := by
    intro q0
    have lo : (I.lo:ℝ)≤0 := by simpa only [q0,mul_zero] using enclosure.lower
    have hi : (0:ℝ)≤(I.hi:ℝ) := by simpa only [q0,mul_zero] using enclosure.upper
    rcases separated with l|h
    · exact not_lt_of_ge lo (by exact_mod_cast l)
    · exact not_lt_of_ge hi (by exact_mod_cast h)
  intro zero
  have norm := cubic_contact_primitive_normalization (z ia) (z ib) (z ic) (z ix)
  rw [zero,mul_zero] at norm
  exact mul_ne_zero (pow_ne_zero 2 xn) nonzero norm.symm

#print axioms real_weight_x_jacobi_cubic_first_primitive_ne_zero

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
