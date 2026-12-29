module
public import RKCert.ReviewedNative.IntegerNewtonMatrix

@[expose] public section
namespace RKResearch.Certified.IntegerNewtonRecursion
open IntegerNewtonDifference IntegerNewtonMatrix
open scoped Matrix Classical BigOperators
noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Multiplicity profile of an assignment of variables to branch slots. -/
def occurrences (f : κ → ι) (i : ι) : ℕ := Fintype.card {k // f k = i}

theorem prod_occurrences {R : Type*} [CommMonoid R] (f : κ → ι) (x : ι → R) :
    ∏ i,x i ^ occurrences f i = ∏ k,x (f k) := by
  classical
  rw [← Fintype.prod_fiberwise' f x]
  simp [occurrences]

theorem weight_occurrences (f : κ → ι) (r : ι → ℕ) :
    weightedOrder r (occurrences f) = ∑ k,r (f k) := by
  classical
  unfold weightedOrder
  rw [← Fintype.sum_fiberwise' f r]
  simp [occurrences,Nat.mul_comm]

abbrev Slots (m : ι → ι → ℕ) (w : ι) := Σ i, Fin (m w i)

theorem slots_occurrences (m : ι → ι → ℕ) (w : ι) :
    occurrences (fun k : Slots m w => k.1) = m w := by
  classical
  funext i
  unfold occurrences
  let e : {k : Slots m w // k.1 = i} ≃ Fin (m w i) :=
    { toFun := fun k => k.property ▸ k.val.2
      invFun := fun k => ⟨⟨i,k⟩,rfl⟩
      left_inv := by rintro ⟨⟨j,k⟩,h⟩; change j = i at h; subst j; rfl
      right_inv := by intro k; rfl }
  simpa using Fintype.card_congr e

theorem branch_lt (m : ι → ι → ℕ) (r : ι → ℕ)
    (hr : ∀ t,r t=1+weightedOrder r (m t)) (w : ι) (k : Slots m w) :
    r k.1 < r w := by
  have ha : r k.1 * m w k.1 ≤ weightedOrder r (m w) :=
    Finset.single_le_sum (f:=fun i=>r i*m w i) (fun i _=>Nat.zero_le _) (Finset.mem_univ _)
  have hm : 1 ≤ m w k.1 := by have := k.2.isLt; omega
  have hb : r k.1 ≤ r k.1 * m w k.1 := by
    simpa using Nat.mul_le_mul_left (r k.1) hm
  rw [hr w]
  omega

/-- Expanding the root recursion over all assignments of variables to
branch slots, followed by the integer difference transform. -/
theorem transformed_recursion_ring {R : Type*} [CommRing R] (m : ι → ι → ℕ)
    (hm : Function.Injective m) (hclosed : ∀ t (x : ι→ℕ), (∀ i,x i≤m t i)→∃ u,m u=x)
    (W B : Matrix ι ι R)
    (hB : B = differenceMatrix m * W)
    (hW : ∀ t w,W t w = ∏ v,(∑ u,stageMatrix m t u * W u v)^m w v)
    (t w : ι) :
    B t w = ∑ f : Slots m w → ι,
      (∏ k,B (f k) k.1) * monomialDifference (m t) (occurrences f) := by
  classical
  have ha (a v : ι) : ∑ u,stageMatrix m a u * W u v = ∑ j,(m a j:R)*B j v := by
    change ((stageMatrix (R:=R) m)*W) a v = _
    have he : stageMatrix m = Matrix.of (fun i j => (m i j:R))*differenceMatrix m := rfl
    rw [he,Matrix.mul_assoc,←hB]
    rfl
  have hb (a : ι) : W a w = ∑ f : Slots m w → ι,
      (∏ k,B (f k) k.1) * ∏ i,(m a i:R)^occurrences f i := by
    rw [hW]
    simp_rw [ha]
    conv_lhs => rw [← slots_occurrences m w,prod_occurrences]
    rw [
      Fintype.prod_sum (fun (k : Slots m w) (j : ι) => (m a j:R)*B j k.1)]
    apply Finset.sum_congr rfl
    intro f _
    rw [prod_occurrences,←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro k _
    ring
  calc
    B t w = ∑ a,differenceMatrix m t a * W a w := by rw [hB]; rfl
    _ = _ := by
      simp_rw [hb,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro f _
      rw [←differenceMatrix_monomial m hm hclosed t (occurrences f),Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring

theorem transformed_recursion (m : ι → ι → ℕ)
    (hm : Function.Injective m) (hclosed : ∀ t (x : ι→ℕ), (∀ i,x i≤m t i)→∃ u,m u=x)
    (W B : Matrix ι ι ℤ)
    (hB : B = differenceMatrix m * W)
    (hW : ∀ t w,W t w = ∏ v,(∑ u,stageMatrix m t u * W u v)^m w v)
    (t w : ι) :
    B t w = ∑ f : Slots m w → ι,
      (∏ k,B (f k) k.1) * monomialDifference (m t) (occurrences f) :=
  transformed_recursion_ring m hm hclosed W B hB hW t w

/-- Recursive symmetry factors are precisely the diagonal of the
transformed weight matrix, and divide every entry of their row. -/
theorem transformed_symmetry (m : ι → ι → ℕ) (r : ι → ℕ) (σ : ι → ℤ)
    (hm : Function.Injective m) (hclosed : ∀ t (x : ι→ℕ), (∀ i,x i≤m t i)→∃ u,m u=x)
    (hr : ∀ t,r t=1+weightedOrder r (m t)) (hpos : ∀ t,0<r t)
    (hσ : ∀ t,σ t = ∏ i,σ i ^ m t i * ((m t i).factorial:ℤ))
    (W B : Matrix ι ι ℤ)
    (hB : B = differenceMatrix m * W)
    (hW : ∀ t w,W t w = ∏ v,(∑ u,stageMatrix m t u * W u v)^m w v) :
    ∀ w, (∀ t,t≠w → r w≤r t → B t w=0) ∧ B w w=σ w ∧ ∀ t,σ t∣B t w := by
  classical
  intro w
  induction w using (measure r).wf.induction with
  | h w ih =>
    let idf : Slots m w → ι := fun k => k.1
    have hrec := transformed_recursion m hm hclosed W B hB hW
    have hc (k : Slots m w) := ih k.1 (branch_lt m r hr w k)
    have hle (f : Slots m w → ι) (hf : ∏ k,B (f k) k.1 ≠ 0) :
        ∀ k,r (f k)≤r k.1 := by
      intro k
      by_contra! hn
      have hz := (hc k).1 (f k) (by intro h; rw [h] at hn; omega) hn.le
      exact hf (Finset.prod_eq_zero (Finset.mem_univ k) hz)
    have hlt (f : Slots m w → ι) (hf : ∏ k,B (f k) k.1 ≠ 0) (hne : f≠idf) :
        weightedOrder r (occurrences f)<weightedOrder r (m w) := by
      rw [weight_occurrences]
      conv_rhs => rw [←slots_occurrences m w,weight_occurrences]
      apply Finset.sum_lt_sum
      · intro k _
        exact hle f hf k
      · obtain ⟨k,hk⟩ := Function.ne_iff.mp hne
        refine ⟨k,Finset.mem_univ k,lt_of_le_of_ne (hle f hf k) ?_⟩
        intro he
        have hz := (hc k).1 (f k) hk he.ge
        exact hf (Finset.prod_eq_zero (Finset.mem_univ k) hz)
    have hterm (t : ι) (ht : r w≤r t) (f : Slots m w → ι) (hne : f≠idf) :
        (∏ k,B (f k) k.1) * monomialDifference (R:=ℤ) (m t) (occurrences f)=0 := by
      by_cases hz : ∏ k,B (f k) k.1=0
      · rw [hz,zero_mul]
      · have hh := hlt f hz hne
        have hwt : weightedOrder r (m w)≤weightedOrder r (m t) := by
          rw [hr w,hr t] at ht
          omega
        rw [monomialDifference_weight_zero r _ _ (hh.trans_le hwt),mul_zero]
    have htop (t : ι) (ht : r w≤r t) :
        B t w = (∏ k : Slots m w,B k.1 k.1 : ℤ) * monomialDifference (m t) (m w) := by
      rw [hrec t w,Finset.sum_eq_single idf]
      · simp only [idf,slots_occurrences]
      · intro f _ hne
        exact hterm t ht f hne
      · simp
    refine ⟨?_,?_,?_⟩
    · intro t hne ht
      rw [htop t ht]
      have hw : weightedOrder r (m w)≤weightedOrder r (m t) := by
        rw [hr w,hr t] at ht
        omega
      rcases lt_or_eq_of_le hw with hlt'|he
      · rw [monomialDifference_weight_zero r _ _ hlt',mul_zero]
      · rw [monomialDifference_equal_weight r _ _ hpos he.symm (fun h=>hne (hm h)),mul_zero]
    · rw [htop w le_rfl,monomialDifference_self,hσ w,Finset.prod_mul_distrib]
      congr 1
      conv_rhs => rw [← slots_occurrences m w,prod_occurrences]
      apply Finset.prod_congr rfl
      intro k _
      exact (hc k).2.1
    · intro t
      rw [hrec t w,hσ t,Finset.prod_mul_distrib]
      apply Finset.dvd_sum
      intro f _
      by_cases ho : ∀ i,m t i≤occurrences f i
      · have hd : (∏ i,σ i^m t i) ∣ ∏ i,σ i^occurrences f i :=
          Finset.prod_dvd_prod_of_dvd _ _ (fun i _=>pow_dvd_pow _ (ho i))
        rw [prod_occurrences] at hd
        have hprod : (∏ k,σ (f k)) ∣ ∏ k,B (f k) k.1 :=
          Finset.prod_dvd_prod_of_dvd _ _ (fun k _=>(hc k).2.2 (f k))
        exact mul_dvd_mul (hd.trans hprod) (monomialDifference_factorial_dvd _ _)
      · push_neg at ho
        rw [monomialDifference_zero _ _ ho,mul_zero]
        exact dvd_zero _


end
end RKResearch.Certified.IntegerNewtonRecursion
