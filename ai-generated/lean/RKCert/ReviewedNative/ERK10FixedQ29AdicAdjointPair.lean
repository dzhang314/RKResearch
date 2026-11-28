module

public import RKCert.ReviewedNative.ERK10FixedQ29AdicAdjointShape

@[expose] public section
namespace RKResearch.Certified.ERK10FixedQ29Adic.Physical
open Nonlinear Polynomial
open scoped BigOperators Ring
noncomputable section
set_option maxHeartbeats 500000

variable {R : Type*} [CommRing R]

theorem rawPair_sub_right (g v z : Site→R) :
    rawPair g (fun j=>v j-z j)=rawPair g v-rawPair g z := by
  simp only [rawPair,mul_sub,Finset.sum_sub_distrib]

theorem rawPair_scale_right (g v : Site→R) (α : R) :
    rawPair g (fun j=>α*v j)=α*rawPair g v := by
  simp only [rawPair,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem rawPair_smul_fun (w g v : Site→R) (α : R) :
    rawPair (fun j=>w j*α*g j) v=α*rawPair (fun j=>w j*g j) v := by
  rw [←rawPair_smul]
  congr 1
  funext j
  ring

theorem rawPair_generalSeries (y h v : Site→R) (f : ℕ→R) (e : ℕ→ℕ) (m : ℕ) :
    rawPair (fun j=>h j*(∑ d ∈ Finset.range m, f d*(y j)^(e d))) v =
      ∑ d ∈ Finset.range m, f d*rawMoment y h v (e d) := by
  calc
    _ = ∑ j : Site, ∑ d ∈ Finset.range m, f d*(h j*(y j)^(e d)*v j) := by
      unfold rawPair
      simp only [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro d _
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [rawMoment,Finset.mul_sum]

theorem rawPair_series (y h v : Site→R) (f : ℕ→R) (m : ℕ) :
    rawPair (fun j=>h j*powerSeries f m (y j)) v =
      ∑ d ∈ Finset.range m, f d*rawMoment y h v d :=
  rawPair_generalSeries y h v f id m

theorem rawPair_primitiveSeries (y h v : Site→R) (f : ℕ→R) (m : ℕ) :
    rawPair (fun j=>h j*primitiveSeries f m (y j)) v =
      ∑ d ∈ Finset.range m, f d*Ring.inverse ((d+1:ℕ):R)*rawMoment y h v (d+1) :=
  rawPair_generalSeries y h v (fun d=>f d*Ring.inverse ((d+1:ℕ):R)) (fun d=>d+1) m

theorem rawPair_transpose (K : Site→Site→R) (g v : Site→R) :
    rawPair g (rawTransact K v) =
      rawPair (fun j=>∑ i : Site,K j i*g i) v := by
  unfold rawPair rawTransact
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem jacobi_as_series (y : R) :
    jacobiJ y=powerSeries (wordTape ([0,1,-14,56,-84,42] : List R)) 6 y := by
  simp [powerSeries,wordTape,Finset.sum_range_succ,jacobiJ]
  ring

section Actual
variable (ρ : R→+*F) [IsLocalHom ρ] (c a b : R)
variable (hp : (decic R).eval c=0) (hc : ρ c=2) (ha : ρ a=11) (hb : ρ b=20)
include ρ hc ha hb

/-- Graded kernels are exactly the indicated subset of the eight physical
columns. This includes all dropped, high, and grade-four chart probes. -/
theorem actual_ann_iff_graded_words (j : ℕ) (hj : j≤4) (v : Site→R) :
    rawAnn c a b j v ↔ ∀ k, rawWordGrade k≤j → rawWordPair c a b v k=0 := by
  by_cases hj4 : j=4
  · subst j
    rw [actual_ann4_iff_words ρ c a b hc ha hb v]
    exact ⟨fun h k _=>h k,fun h k=>h k (rawWordGrade_le4 k)⟩
  have jlt : j<4 := by omega
  have U := rawPair_WordU c a b v
  constructor
  · intro h k hk
    by_cases klt : k.val<4
    · rw [rawPair_WordW c a b v k klt]
      rw [rawWordGrade_first k klt] at hk
      exact h.1 k.val hk
    have kge : 4≤k.val := by omega
    have k6 : k.val<6 := by
      by_contra h6
      rw [rawWordGrade_last k (by omega)] at hk
      omega
    rw [rawWordGrade_mid k kge k6] at hk
    have C : k=4 ∨ k=5 := by
      have K : k.val=4 ∨ k.val=5 := by omega
      exact K.imp Fin.ext Fin.ext
    obtain rfl | rfl := C
    · exact U.1.trans (h.2 0 (by change 4-2≤j at hk; omega))
    · exact U.2.trans (h.2 1 (by change 5-2≤j at hk; omega))
  · intro h
    constructor
    · intro n hn
      let k : Word := ⟨n,by omega⟩
      have kl : k.val<4 := by change n<4; omega
      exact (rawPair_WordW c a b v k kl).symm.trans
        (h k ((rawWordGrade_first k kl).symm ▸ hn))
    · intro n hn
      have H : n=0 ∨ n=1 := by omega
      obtain rfl | rfl := H
      · exact U.1.symm.trans (h 4 (by change 2≤j; omega))
      · exact U.2.symm.trans (h 5 (by change 3≤j; omega))

variable (hRoot : (headQuadratic c).eval a=0) (hOther : b=headSum c-a)
include hp hRoot hOther

theorem actual_pair_transpose_word (k : Word) (v : Site→R) :
    rawWordPair c a b (rawTransact (actualK c a b) v) k =
      rawPair (fun j=>wordTarget c a b j k) v := by
  unfold rawWordPair
  rw [rawPair_transpose]
  congr 1
  funext j
  exact actualK_all_words ρ c a b hp hc ha hb hRoot hOther j k

end Actual
end
end RKResearch.Certified.ERK10FixedQ29Adic.Physical

#print axioms RKResearch.Certified.ERK10FixedQ29Adic.Physical.rawPair_transpose
#print axioms RKResearch.Certified.ERK10FixedQ29Adic.Physical.actual_ann_iff_graded_words
#print axioms RKResearch.Certified.ERK10FixedQ29Adic.Physical.actual_pair_transpose_word
