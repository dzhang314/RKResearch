module

public import RKGaussTwoRootPrimitiveDetTape
public import ERK12WidthEighteenGaussIntervalSound

import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open Polynomial GaussIntervals

noncomputable section

private theorem pairMomentTape_holds {a b x : I} {α β ξ : ℝ}
    (ha : Holds a α) (hb : Holds b β) (hx : Holds x ξ) (r t v : Int) :
    Holds (pairMomentTape a b x r t v)
      ((r:ℝ)*(α*β)-(t:ℝ)*((α+β)*ξ)+(v:ℝ)*(ξ*ξ)) := by
  have h := add_holds (add_holds (mul_holds (point_holds r) (mul_holds ha hb))
      (neg_holds (mul_holds (point_holds t) (mul_holds (add_holds ha hb) hx))))
    (mul_holds (point_holds v) (mul_holds hx hx))
  simpa only [pairMomentTape,sub_eq_add_neg] using h

private theorem intervalExcludesZero_sound {z : I} {x : ℝ} (h : Holds z x)
    (ok : intervalExcludesZero z=true) : x≠0 := by
  intro eq
  have hi : (z.lo:ℝ)≤0 := by simpa only [eq,mul_zero] using h.lower
  have lo : (0:ℝ)≤z.hi := by simpa only [eq,mul_zero] using h.upper
  have z1 : z.lo≤0 := by exact_mod_cast hi
  have z2 : 0≤z.hi := by exact_mod_cast lo
  have h' : 0<z.lo ∨ z.hi<0 := of_decide_eq_true ok
  omega

private theorem pairMomentDetTape_valid (j a b : Fin 6) :
    intervalExcludesZero (pairMomentDetTape j.val a.val b.val)=true := by
  have cases : j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 ∨ j.val=4 ∨ j.val=5 := by
    have := j.isLt
    omega
  have h : pairMomentTargetCheck j.val := by
    rcases cases with e|e|e|e|e|e
    · rw [e]; exact pair_moment_rows_0
    · rw [e]; exact pair_moment_rows_1
    · rw [e]; exact pair_moment_rows_2
    · rw [e]; exact pair_moment_rows_3
    · rw [e]; exact pair_moment_rows_4
    · rw [e]; exact pair_moment_rows_5
  change (List.range 6).all _ = true at h
  have ha := List.all_eq_true.mp h a.val (List.mem_range.mpr a.isLt)
  exact List.all_eq_true.mp ha b.val (List.mem_range.mpr b.isLt)

private def pairNormalOne (a b x : ℝ) : ℝ := 30*(a*b)-20*((a+b)*x)+15*(x*x)
private def pairNormalTwo (a b x : ℝ) : ℝ := 20*(a*b)-15*((a+b)*x)+12*(x*x)
private def pairNormalThree (a b x : ℝ) : ℝ := 15*(a*b)-12*((a+b)*x)+10*(x*x)

private theorem actual_pair_normal_det_ne_zero {a b x : ℝ}
    (ha : (minimumLegendreSix ℝ).eval a=0)
    (hb : (minimumLegendreSix ℝ).eval b=0)
    (hx : (minimumLegendreSix ℝ).eval x=0) :
    pairNormalOne a b x*pairNormalThree a b x-pairNormalTwo a b x*pairNormalTwo a b x≠0 := by
  obtain ⟨z,_,boxes,roots⟩ := real_shifted_legendre_six_exact_boxes
  obtain ⟨ia,rfl⟩ := (roots a).mp ha
  obtain ⟨ib,rfl⟩ := (roots b).mp hb
  obtain ⟨ix,rfl⟩ := (roots x).mp hx
  have bound (i : Fin 6) : Holds (root i.val) (z i) :=
    root_bracket_holds (boxes i).1 (boxes i).2.1
  have m₁ : Holds (pairMomentTape (root ia.val) (root ib.val) (root ix.val) 30 20 15)
      (pairNormalOne (z ia) (z ib) (z ix)) := by
    simpa only [pairNormalOne,Int.cast_ofNat] using
      pairMomentTape_holds (bound ia) (bound ib) (bound ix) 30 20 15
  have m₂ : Holds (pairMomentTape (root ia.val) (root ib.val) (root ix.val) 20 15 12)
      (pairNormalTwo (z ia) (z ib) (z ix)) := by
    simpa only [pairNormalTwo,Int.cast_ofNat] using
      pairMomentTape_holds (bound ia) (bound ib) (bound ix) 20 15 12
  have m₃ : Holds (pairMomentTape (root ia.val) (root ib.val) (root ix.val) 15 12 10)
      (pairNormalThree (z ia) (z ib) (z ix)) := by
    simpa only [pairNormalThree,Int.cast_ofNat] using
      pairMomentTape_holds (bound ia) (bound ib) (bound ix) 15 12 10
  apply intervalExcludesZero_sound _ (pairMomentDetTape_valid ix ia ib)
  simpa only [pairMomentDetTape,sub_eq_add_neg] using
    add_holds (mul_holds m₁ m₃) (neg_holds (mul_holds m₂ m₂))

private theorem primitive_pair_monomial_expansion (a b x : ℝ) (k : ℕ) :
    (primitive (X^k*((X-C a)*(X-C b)))).eval x =
      (a*b/((k+1:ℕ):ℝ))*x^(k+1) -
      ((a+b)/((k+2:ℕ):ℝ))*x^(k+2) + (1/((k+3:ℕ):ℝ))*x^(k+3) := by
  have poly : X^k*((X-C a)*(X-C b)) =
      monomial k (a*b)-monomial (k+1) (a+b)+monomial (k+2) 1 := by
    simp only [← C_mul_X_pow_eq_monomial,map_mul,map_add,map_one,pow_succ,one_mul]
    ring
  rw [poly,map_add,map_sub,eval_add,eval_sub]
  simp only [primitive_monomial,eval_monomial] <;> rfl

/-- The first two affine tests on a complementary two-root shifted
Legendre hull have independent moment rows at every real Legendre
clock. This is an exact finite interval proof, including repeated
choices of roots. -/
theorem real_legendre_pair_primitive_moment_det_ne_zero
    {a b x : ℝ}
    (ha : (minimumLegendreSix ℝ).eval a=0)
    (hb : (minimumLegendreSix ℝ).eval b=0)
    (hx : (minimumLegendreSix ℝ).eval x=0) :
    let V := (X-C a)*(X-C b)
    let m₁ := (primitive (X*V)).eval x
    let m₂ := (primitive (X^2*V)).eval x
    let m₃ := (primitive (X^3*V)).eval x
    m₁*m₃-m₂^2≠0 := by
  dsimp only
  have nx : x≠0 := by intro z; rw [z,minimum_legendre_six_eval] at hx; norm_num at hx
  have e₁ := primitive_pair_monomial_expansion a b x 1
  have e₂ := primitive_pair_monomial_expansion a b x 2
  have e₃ := primitive_pair_monomial_expansion a b x 3
  intro eq
  rw [pow_one] at e₁
  rw [e₁,e₂,e₃] at eq
  apply (actual_pair_normal_det_ne_zero ha hb hx)
  apply (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 6 nx)
  norm_num at eq
  unfold pairNormalOne pairNormalTwo pairNormalThree
  linear_combination 3600*eq

#print axioms real_legendre_pair_primitive_moment_det_ne_zero

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
