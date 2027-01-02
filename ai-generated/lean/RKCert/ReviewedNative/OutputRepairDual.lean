module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset

@[expose] public section
namespace RKResearch.Certified.OutputRepairDual
open scoped BigOperators
variable {I J K : Type*} [Fintype I] [Fintype J]
variable [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The linear order constraints and an absolute dual bound certify a
lower bound on the cost of a signed output correction. -/
theorem dual_bound (M : J→I→K) (r y : J→K) (d : I→K)
    (h : ∀ j, ∑ i,M j i*d i=r j)
    (hy : ∀ i, |∑ j,y j*M j i| ≤ 1) :
    ∑ j,y j*r j ≤ ∑ i,|d i| := by
  classical
  calc
    ∑ j,y j*r j = ∑ j,∑ i,y j*(M j i*d i) := by
      simp only [← Finset.mul_sum,h]
    _ = ∑ i,(∑ j,y j*M j i)*d i := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Finset.sum_mul,mul_assoc]
    _ ≤ ∑ i,|d i| := by
      apply Finset.sum_le_sum
      intro i _
      calc
        _ ≤ |(∑ j,y j*M j i)*d i| := le_abs_self _
        _ = |∑ j,y j*M j i| * |d i| := abs_mul _ _
        _ ≤ 1 * |d i| := mul_le_mul_of_nonneg_right (hy i) (abs_nonneg _)
        _ = _ := one_mul _

theorem dual_optimal (M : J→I→K) (r y : J→K) (d e : I→K)
    (h : ∀ j, ∑ i,M j i*e i=r j)
    (hy : ∀ i, |∑ j,y j*M j i| ≤ 1)
    (he : ∑ j,y j*r j=∑ i,|d i|) :
    ∑ i,|d i| ≤ ∑ i,|e i| := by
  rw [← he]
  exact dual_bound M r y e h hy

end RKResearch.Certified.OutputRepairDual

namespace RKResearch.Certified.OutputRepairDual
open scoped BigOperators
variable {I J K : Type*} [Fintype I]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A supported kernel direction can be removed without increasing the absolute cost. -/
theorem shrink_support (M : J → I → K) (d v : I → K)
    (hv : ∀ j, ∑ i, M j i * v i = 0)
    (hs : ∀ i, d i = 0 → v i = 0)
    (hn : ∃ i, v i ≠ 0) :
    ∃ e : I → K,
      (∀ j, ∑ i, M j i * e i = ∑ i, M j i * d i) ∧
      (∀ i, d i = 0 → e i = 0) ∧
      (∃ i, d i ≠ 0 ∧ e i = 0) ∧
      ∑ i, |e i| ≤ ∑ i, |d i| := by
  classical
  let a : I → K := fun i => v i / d i
  have ha : ∀ i, v i = d i * a i := by
    intro i
    by_cases h : d i = 0
    · simp [h, hs i h]
    · simp [a, div_eq_mul_inv, mul_comm (d i), h]
  have hne : ∃ i, a i ≠ 0 := by
    obtain ⟨i, hi⟩ := hn
    exact ⟨i, fun h => hi (by rw [ha i, h, mul_zero])⟩
  have step (z : I → K) (hz : ∀ j, ∑ i, M j i * (d i * z i) = 0)
      (hcost : ∑ i, |d i| * z i ≤ 0) (hneg : ∃ i, z i < 0)
      (hzero : ∀ i, d i = 0 → z i = 0) :
      ∃ e : I → K,
        (∀ j, ∑ i, M j i * e i = ∑ i, M j i * d i) ∧
        (∀ i, d i = 0 → e i = 0) ∧
        (∃ i, d i ≠ 0 ∧ e i = 0) ∧
        ∑ i, |e i| ≤ ∑ i, |d i| := by
    let S : Finset K := Finset.univ.image z
    have hS : S.Nonempty := by
      obtain ⟨i, hi⟩ := hneg
      exact ⟨z i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
    let m := S.min' hS
    have hm : ∀ i, m ≤ z i := fun i => Finset.min'_le S _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    have hlt : m < 0 := by
      obtain ⟨i, hi⟩ := hneg
      exact lt_of_le_of_lt (hm i) hi
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (Finset.min'_mem S hS)
    change z k = m at hk
    let l := (-1 : K) / m
    have hl : 0 < l := div_pos_of_neg_of_neg (neg_lt_zero.mpr zero_lt_one) hlt
    have hlm : l * m = -1 := div_mul_cancel₀ _ (ne_of_lt hlt)
    have hp : ∀ i, 0 ≤ 1 + l * z i := by
      intro i
      have hh := mul_le_mul_of_nonneg_left (hm i) hl.le
      rw [hlm] at hh
      exact (neg_le_iff_add_nonneg'.mp hh)
    let e : I → K := fun i => d i * (1 + l * z i)
    refine ⟨e, ?_, ?_, ?_, ?_⟩
    · intro j
      simp only [e, mul_add, mul_one]
      simp only [Finset.sum_add_distrib]
      change (∑ i, M j i * d i) + (∑ i, M j i * (d i * (l * z i))) = _
      have hh : ∑ i, M j i * (d i * (l * z i)) = l * ∑ i, M j i * (d i * z i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ac_rfl
      rw [hh, hz, mul_zero, add_zero]
    · intro i hi
      simp [e, hi]
    · refine ⟨k, ?_, ?_⟩
      · intro h
        rw [hzero k h] at hk
        exact (ne_of_lt hlt) hk.symm
      · simp [e, hk, hlm]
    · calc
        ∑ i, |e i| = ∑ i, |d i| * (1 + l * z i) := by
          apply Finset.sum_congr rfl
          intro i _
          change |d i * (1 + l * z i)| = _
          rw [abs_mul, abs_of_nonneg (hp i)]
        _ = (∑ i, |d i|) + l * (∑ i, |d i| * z i) := by
          simp only [mul_add, mul_one, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro i _
          ac_rfl
        _ ≤ ∑ i, |d i| := by
          exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hl.le hcost)
  have hza : ∀ i, d i = 0 → a i = 0 := by
    intro i hi
    simp [a, hi]
  by_cases hc : ∑ i, |d i| * a i ≤ 0
  · apply step a (by simpa only [← ha] using hv) hc ?_ hza
    by_contra h
    push Not at h
    obtain ⟨i, hi⟩ := hne
    have hd : d i ≠ 0 := fun hd => hi (hza i hd)
    have hpos : 0 < |d i| * a i := mul_pos (abs_pos.mpr hd) (lt_of_le_of_ne (h i) (Ne.symm hi))
    exact (not_lt_of_ge hc) (lt_of_lt_of_le hpos (Finset.single_le_sum (fun k _ => mul_nonneg (abs_nonneg _) (h k)) (Finset.mem_univ i)))
  · apply step (fun i => -a i) ?_ ?_ ?_ (fun i hi => neg_eq_zero.mpr (hza i hi))
    · intro j
      simp only [mul_neg, Finset.sum_neg_distrib, ← ha, hv, neg_zero]
    · simpa only [mul_neg, Finset.sum_neg_distrib, neg_nonpos] using (le_of_lt (lt_of_not_ge hc))
    · by_contra h
      push Not at h
      have hf : ∀ i, a i ≤ 0 := by
        intro i
        exact neg_nonneg.mp (h i)
      exact hc (Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) (hf i))

/-- Every feasible correction has a no-more-expensive correction whose
support contains no nonzero kernel direction. -/
theorem reduce_support (M : J → I → K) (d : I → K) :
    ∃ e : I → K,
      (∀ j, ∑ i, M j i * e i = ∑ i, M j i * d i) ∧
      (∀ i, d i = 0 → e i = 0) ∧
      (∀ v : I → K, (∀ j, ∑ i, M j i * v i = 0) →
        (∀ i, e i = 0 → v i = 0) → ∀ i, v i = 0) ∧
      ∑ i, |e i| ≤ ∑ i, |d i| := by
  classical
  let support (x : I → K) := Finset.univ.filter (fun i => x i ≠ 0)
  generalize h : (support d).card = n
  induction n using Nat.strong_induction_on generalizing d
  rename_i n ih
  by_cases hk : ∀ v : I → K, (∀ j, ∑ i, M j i * v i = 0) →
      (∀ i, d i = 0 → v i = 0) → ∀ i, v i = 0
  · exact ⟨d, fun _ => rfl, fun _ hi => hi, hk, le_rfl⟩
  · push Not at hk
    obtain ⟨v, hv, hs, i, hi⟩ := hk
    obtain ⟨e, he, hez, ⟨k, hdk, hek⟩, hcost⟩ :=
      shrink_support M d v hv hs ⟨i, hi⟩
    have hsub : support e ⊆ support d := by
      intro i hi
      simp only [support, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact fun hz => hi (hez i hz)
    have hstrict : support e ⊂ support d := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨hsub, ?_⟩
      intro hh
      have hmem : k ∈ support d := by simp [support, hdk]
      rw [← hh] at hmem
      simp [support, hek] at hmem
    have hlt : (support e).card < n := h ▸ Finset.card_lt_card hstrict
    obtain ⟨f, hf, hfz, hfk, hfc⟩ := ih _ hlt e rfl
    exact ⟨f, fun j => (hf j).trans (he j), fun i hi => hfz i (hez i hi),
      hfk, hfc.trans hcost⟩

/-- The absolute-cost minimum exists over an arbitrary ordered field,
without completeness or compactness assumptions. -/
theorem minimum_attained (M : J → I → K) (d : I → K) :
    ∃ e : I → K,
      (∀ j, ∑ i, M j i * e i = ∑ i, M j i * d i) ∧
      ∀ f : I → K, (∀ j, ∑ i, M j i * f i = ∑ i, M j i * d i) →
        ∑ i, |e i| ≤ ∑ i, |f i| := by
  classical
  let support (x : I → K) := Finset.univ.filter (fun i => x i ≠ 0)
  let feasible (x : I → K) := ∀ j, ∑ i, M j i * x i = ∑ i, M j i * d i
  let cost (x : I → K) := ∑ i, |x i|
  let candidate (S : Finset I) : I → K :=
    if h : ∃ x, feasible x ∧ support x = S then Classical.choose h else d
  have hfeas (S : Finset I) : feasible (candidate S) := by
    unfold candidate
    split
    · exact (Classical.choose_spec (show ∃ x, feasible x ∧ support x = S from by assumption)).1
    · exact fun _ => rfl
  let costs := (Finset.univ.powerset : Finset (Finset I)).image (fun S => cost (candidate S))
  have hcosts : costs.Nonempty := by
    exact ⟨cost (candidate ∅), Finset.mem_image.mpr ⟨∅, by simp, rfl⟩⟩
  obtain ⟨S, _, hS⟩ := Finset.mem_image.mp (Finset.min'_mem costs hcosts)
  refine ⟨candidate S, hfeas S, ?_⟩
  intro f hf
  obtain ⟨g, hg, _, hkernel, hcg⟩ := reduce_support M f
  have hgf : feasible g := fun j => (hg j).trans (hf j)
  have hmem : ∃ x, feasible x ∧ support x = support g := ⟨g, hgf, rfl⟩
  have hsup : support (candidate (support g)) = support g := by
    simp only [candidate, dite_eq_left hmem]
    exact (Classical.choose_spec hmem).2
  have heq : candidate (support g) = g := by
    have hz := hkernel (fun i => candidate (support g) i - g i) (by
      intro j
      simp only [mul_sub, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr ((hfeas (support g) j).trans (hgf j).symm)) (by
      intro i hi
      have hn : i ∉ support g := by simp [support, hi]
      rw [← hsup] at hn
      have hz : candidate (support g) i = 0 := by simpa [support] using hn
      simp [hz, hi])
    funext i
    exact sub_eq_zero.mp (hz i)
  have hm : cost (candidate (support g)) ∈ costs :=
    Finset.mem_image.mpr ⟨support g, Finset.mem_powerset.mpr (Finset.subset_univ _), rfl⟩
  have hmin := Finset.min'_le costs _ hm
  rw [← hS, heq] at hmin
  exact hmin.trans hcg

/-- A minimum can always be chosen on independent constraint columns,
expressed by injectivity on the surviving support. -/
theorem minimum_attained_sparse (M : J → I → K) (d : I → K) :
    ∃ e : I → K,
      (∀ j, ∑ i, M j i * e i = ∑ i, M j i * d i) ∧
      (∀ v : I → K, (∀ j, ∑ i, M j i * v i = 0) →
        (∀ i, e i = 0 → v i = 0) → ∀ i, v i = 0) ∧
      ∀ f : I → K, (∀ j, ∑ i, M j i * f i = ∑ i, M j i * d i) →
        ∑ i, |e i| ≤ ∑ i, |f i| := by
  obtain ⟨x, hx, hmin⟩ := minimum_attained M d
  obtain ⟨e, he, _, hk, hc⟩ := reduce_support M x
  exact ⟨e, fun j => (he j).trans (hx j), hk, fun f hf => hc.trans (hmin f hf)⟩

end RKResearch.Certified.OutputRepairDual
