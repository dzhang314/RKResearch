module
public import ERK12GaussFirstClockRatioReceipts
public import ERK12WidthEighteenGaussRealRootBoxes
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open Polynomial GaussIntervals
noncomputable section

private def targetLo (k : Fin 5) : ℝ :=
  ((firstClockRatioTarget k).lo:ℝ)/((firstClockRatioTarget k).den:ℝ)

private def targetHi (k : Fin 5) : ℝ :=
  ((firstClockRatioTarget k).hi:ℝ)/((firstClockRatioTarget k).den:ℝ)

private theorem gauss_lo_times_den (i : Fin 6) :
    realGaussLo i*(D:ℝ)=((root i.val).lo:ℝ) := by
  change (((root i.val).lo:ℝ)/(D:ℝ))*(D:ℝ)=_
  exact div_mul_cancel₀ _ (by norm_num [D])

private theorem gauss_hi_times_den (i : Fin 6) :
    realGaussHi i*(D:ℝ)=((root i.val).hi:ℝ) := by
  change (((root i.val).hi:ℝ)/(D:ℝ))*(D:ℝ)=_
  exact div_mul_cancel₀ _ (by norm_num [D])

private theorem actual_ratio_avoids_target {x y : ℝ}
    (hx : (minimumLegendreSix ℝ).eval x=0) (hy : (minimumLegendreSix ℝ).eval y=0)
    (k : Fin 5) :
    y/x<targetLo k ∨ targetHi k<y/x := by
  obtain ⟨z,_,boxes,exactRoots⟩ := real_shifted_legendre_six_exact_boxes
  obtain ⟨i,xi⟩ := (exactRoots x).mp hx
  obtain ⟨j,yj⟩ := (exactRoots y).mp hy
  have xl : realGaussLo i<x := xi ▸ (boxes i).1
  have xu : x<realGaussHi i := xi ▸ (boxes i).2.1
  have yl : realGaussLo j<y := yj ▸ (boxes j).1
  have yu : y<realGaussHi j := yj ▸ (boxes j).2.1
  have xp : 0<x := (real_gauss_bracket_order i).1.trans xl
  let a := firstClockRatioTarget k
  have d : 0<(a.den:ℝ) := by exact_mod_cast (first_clock_ratio_target_pos k).1
  have l : 0<(a.lo:ℝ) := by exact_mod_cast (first_clock_ratio_target_pos k).2.1
  have h : 0<(a.hi:ℝ) := by exact_mod_cast (first_clock_ratio_target_pos k).2.2
  have DD : 0<(D:ℝ) := by norm_num [D]
  rcases first_clock_gauss_ratio_receipts i j k with off|off
  · have intLift : ((root j.val).hi:ℝ)*(a.den:ℝ) <
        (a.lo:ℝ)*((root i.val).lo:ℝ) := by exact_mod_cast off
    have via : realGaussHi j*(a.den:ℝ)<(a.lo:ℝ)*realGaussLo i := by
      apply lt_of_mul_lt_mul_right _ DD.le
      rw [mul_right_comm (realGaussHi j),gauss_hi_times_den,mul_assoc,gauss_lo_times_den]
      exact intLift
    apply Or.inl
    change y/x<(a.lo:ℝ)/(a.den:ℝ)
    exact (div_lt_div_iff₀ xp d).2
      ((mul_lt_mul_of_pos_right yu d).trans (via.trans (mul_lt_mul_of_pos_left xl l)))
  · have intLift : (a.hi:ℝ)*((root i.val).hi:ℝ) <
        ((root j.val).lo:ℝ)*(a.den:ℝ) := by exact_mod_cast off
    have via : (a.hi:ℝ)*realGaussHi i<realGaussLo j*(a.den:ℝ) := by
      apply lt_of_mul_lt_mul_right _ DD.le
      rw [mul_assoc,gauss_hi_times_den,mul_right_comm (realGaussLo j),gauss_lo_times_den]
      exact intLift
    apply Or.inr
    change (a.hi:ℝ)/(a.den:ℝ)<y/x
    exact (div_lt_div_iff₀ d xp).2
      ((mul_lt_mul_of_pos_left xu h).trans (via.trans (mul_lt_mul_of_pos_right yl d)))

private theorem quadratic_first_clock_left_box {x : ℝ}
    (half : x≤(1:ℝ)/2) (root : 14*x^2-14*x+3=0) :
    311/1000≤x ∧ x≤312/1000 := by
  constructor
  · by_contra! low
    have prod := mul_pos_of_neg_of_neg (show x-(311:ℝ)/1000<0 by linarith)
      (show x+(311:ℝ)/1000-1<0 by linarith)
    nlinarith
  · by_contra! high
    have prod := mul_neg_of_pos_of_neg (show x-(312:ℝ)/1000>0 by linarith)
      (show x+(312:ℝ)/1000-1<0 by linarith)
    nlinarith

/-- Independent real receipt: no ratio of two actual shifted Legendre-six
roots is one of the exact-eight first-clock candidates. No labels are
ordered by their original tableau indices. -/
theorem real_gauss_first_clock_ratios_excluded {x y : ℝ}
    (hx : (minimumLegendreSix ℝ).eval x=0) (hy : (minimumLegendreSix ℝ).eval y=0) :
    y/x≠1/2 ∧ y/x≠3/7 ∧ y/x≠4/7 ∧ 14*(y/x)^2-14*(y/x)+3≠0 := by
  have b0 := actual_ratio_avoids_target hx hy 0
  have b1 := actual_ratio_avoids_target hx hy 1
  have b2 := actual_ratio_avoids_target hx hy 2
  have b3 := actual_ratio_avoids_target hx hy 3
  have b4 := actual_ratio_avoids_target hx hy 4
  norm_num [targetLo,targetHi,firstClockRatioTarget] at b0 b1 b2 b3 b4
  refine ⟨b0,b1,b2,?_⟩
  intro root
  by_cases half : y/x≤(1:ℝ)/2
  · have box := quadratic_first_clock_left_box half root
    rcases b3 with l|h <;> linarith [box.1,box.2]
  · have flip : 14*(1-y/x)^2-14*(1-y/x)+3=0 := by nlinarith
    have room : 1-y/x≤(1:ℝ)/2 := by linarith
    have box := quadratic_first_clock_left_box room flip
    rcases b4 with l|h <;> linarith [box.1,box.2]

#print axioms real_gauss_first_clock_ratios_excluded

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
