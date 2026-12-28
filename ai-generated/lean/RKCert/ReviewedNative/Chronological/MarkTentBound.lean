module
public import RKCert.ReviewedNative.Chronological.PhysicalMarkCount
import Mathlib.Order.Interval.Finset.Fin

@[expose] public section
namespace RKResearch.Certified.Graded.Chronological
open scoped Classical
noncomputable section

def tentCount (n : ℕ) : ℕ :=
  ∑ i : Fin n,min i.val (n-1-i.val)

theorem tentCount_two_step (n : ℕ) : tentCount (n+2)=tentCount n+n := by
  unfold tentCount
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,zero_min,zero_add]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_succ,Fin.val_castSucc,Fin.val_last]
  have he (i : Fin n) : min (i.val+1) (n+2-1-(i.val+1))=min i.val (n-1-i.val)+1 := by
    have hi := i.isLt
    omega
  simp only [he]
  rw [Finset.sum_add_distrib]
  simp

theorem tentCount_bound (n : ℕ) : 4*tentCount n≤n*n := by
  induction n using Nat.strong_induction_on
  rename_i n ih
  rcases n with _|n
  · simp [tentCount]
  rcases n with _|n
  · simp [tentCount]
  have h := ih n (by omega)
  rw [tentCount_two_step]
  rw [Nat.mul_add]
  calc
    _ ≤ n*n+4*n+4 := by omega
    _ = _ := by ring

/-- Strictly earlier and later rank counts are bounded by the
corresponding counts in any monotone enumeration, including ties. -/
theorem ordered_mark_tent_bound {α : Type*} [LinearOrder α] {n : ℕ}
    (r : Fin n→α) (hr : Monotone r) :
    4*(∑ i : Fin n,min (Finset.univ.filter (fun j=>r j < r i)).card
      (Finset.univ.filter (fun j=>r i < r j)).card)≤n*n := by
  have hl (i : Fin n) : (Finset.univ.filter (fun j=>r j < r i)).card≤ i.val := by
    rw [← Fin.card_Iio i]
    apply Finset.card_le_card
    intro j hj
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Iio] at hj ⊢
    exact lt_of_not_ge (fun h=>not_lt_of_ge (hr h) hj)
  have hu (i : Fin n) : (Finset.univ.filter (fun j=>r i < r j)).card≤n-1-i.val := by
    rw [← Fin.card_Ioi i]
    apply Finset.card_le_card
    intro j hj
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Ioi] at hj ⊢
    exact lt_of_not_ge (fun h=>not_lt_of_ge (hr h) hj)
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>min_le_min (hl i) (hu i))
  exact (Nat.mul_le_mul_left _ hs).trans (tentCount_bound n)


structure RankedMark (n : ℕ) where
  index : Fin n

def rankedMarkEquiv (n : ℕ) : RankedMark n≃Fin n :=
  ⟨RankedMark.index,RankedMark.mk,fun _=>rfl,fun _=>rfl⟩

instance (n : ℕ) : Fintype (RankedMark n) := Fintype.ofEquiv (Fin n) (rankedMarkEquiv n).symm

/-- A finite collection of ranks admits a monotone enumeration.
Tie-breaking uses its original index only for the enumeration. -/
theorem exists_monotone_mark_order {α : Type*} [LinearOrder α] {n : ℕ}
    (r : Fin n→α) : ∃ e : Fin n≃Fin n,Monotone (r∘e) := by
  let f : RankedMark n→Lex (α×Fin n) := fun i=>toLex (r i.index,i.index)
  have hf : Function.Injective f := by
    intro i j h
    exact (rankedMarkEquiv n).injective (congrArg Prod.snd (toLex.injective h))
  letI : LinearOrder (RankedMark n) := LinearOrder.lift' f hf
  have hc : Fintype.card (RankedMark n)=n := by rw [Fintype.card_congr (rankedMarkEquiv n),Fintype.card_fin]
  let o := Fintype.orderIsoFinOfCardEq (RankedMark n) hc
  let e : Fin n≃Fin n := o.toEquiv.trans (rankedMarkEquiv n)
  refine ⟨e,?_⟩
  intro i j hij
  have hh : o i≤o j := o.monotone hij
  change f (o i)≤f (o j) at hh
  have he := Prod.Lex.toLex_le_toLex.mp hh
  rcases he with h|h
  · exact h.le
  · exact h.1.le

def strictRankBelow {α : Type*} [LinearOrder α] {n : ℕ} (r : Fin n→α) (i : Fin n) : ℕ :=
  (Finset.univ.filter (fun j=>r j < r i)).card

def strictRankAbove {α : Type*} [LinearOrder α] {n : ℕ} (r : Fin n→α) (i : Fin n) : ℕ :=
  (Finset.univ.filter (fun j=>r i < r j)).card

theorem strictRankBelow_reindex {α : Type*} [LinearOrder α] {n : ℕ} (r : Fin n→α)
    (e : Fin n≃Fin n) (i : Fin n) :
    strictRankBelow (r∘e) i=strictRankBelow r (e i) := by
  unfold strictRankBelow
  have he : (Finset.univ.filter (fun j=>r j < r (e i))).map e.symm.toEmbedding=
      Finset.univ.filter (fun j=>(r∘e) j < (r∘e) i) := by
    ext j
    simp
  rw [← he,Finset.card_map]

theorem strictRankAbove_reindex {α : Type*} [LinearOrder α] {n : ℕ} (r : Fin n→α)
    (e : Fin n≃Fin n) (i : Fin n) :
    strictRankAbove (r∘e) i=strictRankAbove r (e i) := by
  unfold strictRankAbove
  have he : (Finset.univ.filter (fun j=>r (e i) < r j)).map e.symm.toEmbedding=
      Finset.univ.filter (fun j=>(r∘e) i < (r∘e) j) := by
    ext j
    simp
  rw [← he,Finset.card_map]

/-- Global tent bound on the ranks of all marks, with arbitrary
repetitions, using only finite sums (no probability or integration). -/
theorem mark_tent_bound {α : Type*} [LinearOrder α] {n : ℕ} (r : Fin n→α) :
    4*(∑ i : Fin n,min (strictRankBelow r i) (strictRankAbove r i))≤n*n := by
  obtain ⟨e,he⟩ := exists_monotone_mark_order r
  have h := ordered_mark_tent_bound (r∘e) he
  change 4*(∑ i : Fin n,min (strictRankBelow (r∘e) i) (strictRankAbove (r∘e) i))≤n*n at h
  simp only [strictRankBelow_reindex,strictRankAbove_reindex] at h
  rw [← Fintype.sum_equiv e (fun i=>min (strictRankBelow r (e i)) (strictRankAbove r (e i)))
     (fun i=>min (strictRankBelow r i) (strictRankAbove r i)) (fun _=>rfl)]
  exact h


/-- The mark-weight contribution to the P sum, in any ordered field.
The bound is unchanged by repeated ranks. -/
theorem weighted_mark_tent_bound {α F : Type*} [LinearOrder α] [Field F]
    [LinearOrder F] [IsStrictOrderedRing F] {n : ℕ}
    (r : Fin n→α) (H : Fin n→F) (η S : F) (hS : 0 < S)
    (hH : ∀ i,H i≤η+(min (strictRankBelow r i) (strictRankAbove r i):ℕ)/S) :
    (∑ i,H i)≤n*η+(n:F)^2/(4*S) := by
  have h := mark_tent_bound r
  have hc : (4:F)*(∑ i : Fin n,(min (strictRankBelow r i) (strictRankAbove r i):ℕ))≤(n:F)^2 := by
    rw [pow_two]
    exact_mod_cast h
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>hH i)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  simp only [div_eq_mul_inv,← Finset.sum_mul,← Nat.cast_sum] at hs
  rw [← div_eq_mul_inv] at hs
  refine hs.trans (add_le_add_right ?_ _)
  have h4 : (0:F)<4 := by norm_num
  have hq : (∑ i : Fin n,(min (strictRankBelow r i) (strictRankAbove r i):ℕ):ℕ)≤(n:F)^2/4 := by
    apply (le_div_iff₀ h4).mpr
    rwa [mul_comm]
  exact (div_le_div_of_nonneg_right hq hS.le).trans_eq (by rw [div_div])

end
end RKResearch.Certified.Graded.Chronological
