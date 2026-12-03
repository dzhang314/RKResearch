module

public import RKCert.ReviewedNative.FiveCardinalMomentGrid
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.FiveCardinal
open MomentWindow
variable {K : Type*} [Field K]

/-- Four true mass moments and a reference fifth coefficient.  The
last coefficient is not an assumed order condition. -/
structure Paid (X Z t v : K) (m n q : Slot→K) (W V : ℕ→K) (K0 K1 : K) : Prop where
  full : ∀ k,k≤4→W k=sample m (sites X Z t v) k
  part : ∀ k,k<4→sample n (sites X Z t v) k=V k
  sq0 : K0=sample q (sites X Z t v) 0
  sq1 : K1=sample q (sites X Z t v) 1

def weight (X Z t v : K) (i : Site) :=
  (label X Z i-t)*(label X Z i-v)*Fi X Z i (label X Z i)
def lambda (W V : ℕ→K) (X Z t v k1 : K) :=
  k1*fixedRead W X Z t v .first-fixedRead V X Z t v .first

variable {X Z t v : K} {m n q : Slot→K} {W V : ℕ→K} {K0 K1 : K}
variable (P : Paid X Z t v m n q W V K0 K1)
include P

theorem reported_m (i : Site) : fixedRead W X Z t v i=m (atFixed i)*weight X Z t v i := by
  rw [fixed_agree _ _ _ _ _ _ i P.full,fixed_true]
  unfold weight
  ring

theorem reported_n (i : Site) : fixedRead V X Z t v i+(sample n (sites X Z t v) 4 - V 4)=
    n (atFixed i)*weight X Z t v i := by
  rw [←fixed_gap _ _ _ _ _ _ i P.part,fixed_true]
  unfold weight
  ring

/-- This recovery of the missing fourth moment does not invert the
cardinal at the first fixed site. -/
theorem true_lambda {k1 : K} (h : n .first=k1*m .first) :
    lambda W V X Z t v k1=sample n (sites X Z t v) 4 - V 4 := by
  have a:=reported_m P .first
  have b:=reported_n P .first
  change fixedRead V X Z t v .first+_=n .first*_ at b
  change fixedRead W X Z t v .first=m .first*_ at a
  rw [h] at b
  unfold lambda
  linear_combination k1*a-b

omit P in
theorem origin_weight (cx : X≠0) (cz : Z≠0) (ct : t≠0) (cv : v≠0) :
    weight X Z t v .zero≠0 := by
  simp only [weight,label,Fi,outside,hull,mul_one,zero_sub]
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ct) (neg_ne_zero.mpr cv))
    (mul_ne_zero (neg_ne_zero.mpr cx) (neg_ne_zero.mpr cz))

/-- Only the origin cardinal must be nonzero. The two other fixed
sites may collide with either of the two donor labels. -/
theorem fixed_ratios (k : Site→K) (cx : X≠0) (cz : Z≠0) (ct : t≠0) (cv : v≠0)
    (h1 : n .first=k .first*m .first) (h2 : n .second=k .second*m .second)
    (h0 : fixedRead V X Z t v .zero+lambda W V X Z t v (k .first)=k .zero*fixedRead W X Z t v .zero)
    (i : Site) : n (atFixed i)=k i*m (atFixed i) := by
  cases i with
  | first=>exact h1
  | second=>exact h2
  | zero=>
    rw [true_lambda P h1,reported_n P .zero,reported_m P .zero] at h0
    exact mul_right_cancel₀ (origin_weight cx cz ct cv) (by simpa only [mul_assoc] using h0)

theorem donor_mass {k1 : K} (h : n .first=k1*m .first) :
    donorRead W X Z v=m .left*F X Z t*(t-v) ∧
    donorRead V X Z v+lambda W V X Z t v k1=n .left*F X Z t*(t-v) := by
  constructor
  · rw [donor_agree _ _ _ _ _ P.full,donor_true]
  · rw [true_lambda P h,←donor_gap _ _ _ _ _ P.part,donor_true]

end RKResearch.Certified.FiveCardinal
