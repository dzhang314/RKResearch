module
public import ERK12WidthEighteenGaussRealRootBoxes
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen.GaussIntervals

noncomputable section

/-- The scaled real interpretation of an exact integer interval. -/
structure Holds (z : I) (x : ℝ) : Prop where
  positive : 0<(z.den:ℝ)
  lower : (z.lo:ℝ) ≤ (z.den:ℝ)*x
  upper : (z.den:ℝ)*x ≤ (z.hi:ℝ)

theorem point_holds (n : Int) : Holds (point n) (n:ℝ) := by
  constructor <;> simp [point]

theorem add_holds {a b : I} {x y : ℝ} (ha : Holds a x) (hb : Holds b y) : Holds (add a b) (x+y) := by
  refine ⟨?_,?_,?_⟩
  · simpa only [add,Int.cast_mul] using mul_pos ha.positive hb.positive
  · simp only [add,Int.cast_add,Int.cast_mul]
    calc
      _ ≤ ((a.den:ℝ)*x)*(b.den:ℝ)+((b.den:ℝ)*y)*(a.den:ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_right ha.lower hb.positive.le)
          (mul_le_mul_of_nonneg_right hb.lower ha.positive.le)
      _ = _ := by ring
  · simp only [add,Int.cast_add,Int.cast_mul]
    calc
      _ = ((a.den:ℝ)*x)*(b.den:ℝ)+((b.den:ℝ)*y)*(a.den:ℝ) := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right ha.upper hb.positive.le)
        (mul_le_mul_of_nonneg_right hb.upper ha.positive.le)

theorem neg_holds {a : I} {x : ℝ} (ha : Holds a x) : Holds (neg a) (-x) := by
  exact ⟨ha.positive,
    by simpa only [neg,Int.cast_neg,mul_neg] using neg_le_neg ha.upper,
    by simpa only [neg,Int.cast_neg,mul_neg] using neg_le_neg ha.lower⟩

private theorem corner_lower {a b c d x y : ℝ}
    (ax : a≤x) (xb : x≤b) (cy : c≤y) (yd : y≤d) :
    min (min (a*c) (a*d)) (min (b*c) (b*d))≤x*y := by
  let m := min (min (a*c) (a*d)) (min (b*c) (b*d))
  have ac : m≤a*c := (min_le_left _ _).trans (min_le_left _ _)
  have ad : m≤a*d := (min_le_left _ _).trans (min_le_right _ _)
  have bc : m≤b*c := (min_le_right _ _).trans (min_le_left _ _)
  have bd : m≤b*d := (min_le_right _ _).trans (min_le_right _ _)
  by_cases yp : 0≤y
  · have mark := mul_le_mul_of_nonneg_right ax yp
    by_cases ap : 0≤a
    · exact ac.trans ((mul_le_mul_of_nonneg_left cy ap).trans mark)
    · exact ad.trans ((mul_le_mul_of_nonpos_left yd (le_of_lt (lt_of_not_ge ap))).trans mark)
  · have mark := mul_le_mul_of_nonpos_right xb (le_of_lt (lt_of_not_ge yp))
    by_cases bp : 0≤b
    · exact bc.trans ((mul_le_mul_of_nonneg_left cy bp).trans mark)
    · exact bd.trans ((mul_le_mul_of_nonpos_left yd (le_of_lt (lt_of_not_ge bp))).trans mark)

private theorem corner_upper {a b c d x y : ℝ}
    (ax : a≤x) (xb : x≤b) (cy : c≤y) (yd : y≤d) :
    x*y≤max (max (a*c) (a*d)) (max (b*c) (b*d)) := by
  let m := max (max (a*c) (a*d)) (max (b*c) (b*d))
  have ac : a*c≤m := (le_max_left _ _).trans (le_max_left _ _)
  have ad : a*d≤m := (le_max_right _ _).trans (le_max_left _ _)
  have bc : b*c≤m := (le_max_left _ _).trans (le_max_right _ _)
  have bd : b*d≤m := (le_max_right _ _).trans (le_max_right _ _)
  by_cases yp : 0≤y
  · have mark := mul_le_mul_of_nonneg_right xb yp
    by_cases bp : 0≤b
    · exact mark.trans ((mul_le_mul_of_nonneg_left yd bp).trans bd)
    · exact mark.trans ((mul_le_mul_of_nonpos_left cy (le_of_lt (lt_of_not_ge bp))).trans bc)
  · have mark := mul_le_mul_of_nonpos_right ax (le_of_lt (lt_of_not_ge yp))
    by_cases ap : 0≤a
    · exact mark.trans ((mul_le_mul_of_nonneg_left yd ap).trans ad)
    · exact mark.trans ((mul_le_mul_of_nonpos_left cy (le_of_lt (lt_of_not_ge ap))).trans ac)

theorem mul_holds {a b : I} {x y : ℝ} (ha : Holds a x) (hb : Holds b y) : Holds (mul a b) (x*y) := by
  refine ⟨?_,?_,?_⟩
  · simpa only [mul,Int.cast_mul] using mul_pos ha.positive hb.positive
  · simp only [mul,Int.cast_mul,Int.cast_min]
    calc
      _ ≤ ((a.den:ℝ)*x)*((b.den:ℝ)*y) := corner_lower ha.lower ha.upper hb.lower hb.upper
      _ = _ := by ring
  · simp only [mul,Int.cast_mul,Int.cast_max]
    calc
      _ = ((a.den:ℝ)*x)*((b.den:ℝ)*y) := by ring
      _ ≤ _ := corner_upper ha.lower ha.upper hb.lower hb.upper

theorem strong_sign_sound {a : I} {x : ℝ} (hx : Holds a x) (nonzero : strongSign a≠0) : x≠0 := by
  intro z
  have dn : (0:Int)<a.den := by exact_mod_cast hx.positive
  have low : (a.lo:ℝ)≤0 := by simpa only [z,mul_zero] using hx.lower
  have high : (0:ℝ)≤a.hi := by simpa only [z,mul_zero] using hx.upper
  have il : a.lo≤0 := by exact_mod_cast low
  have iu : (0:Int)≤a.hi := by exact_mod_cast high
  have noPos : ¬ a.lo*100000>a.den*60 := by omega
  have noNeg : ¬ a.hi*100000 < -(a.den*60) := by omega
  simp [strongSign,noPos,noNeg] at nonzero

theorem root_bracket_holds {i : Fin 6} {x : ℝ}
    (lo : realGaussLo i<x) (hi : x<realGaussHi i) : Holds (root i.val) x := by
  have dp : 0<((root i.val).den:ℝ) := by norm_num [root,D]
  refine ⟨dp,?_,?_⟩
  · change ((root i.val).lo:ℝ)/((root i.val).den:ℝ)<x at lo
    simpa only [mul_comm] using ((div_lt_iff₀ dp).mp lo).le
  · change x<((root i.val).hi:ℝ)/((root i.val).den:ℝ) at hi
    simpa only [mul_comm] using ((lt_div_iff₀ dp).mp hi).le

#print axioms add_holds
#print axioms mul_holds
#print axioms strong_sign_sound
#print axioms root_bracket_holds

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen.GaussIntervals
end
