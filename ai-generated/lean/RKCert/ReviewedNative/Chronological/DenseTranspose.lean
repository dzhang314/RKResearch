module
public import RKCert.ReviewedNative.Chronological.DenseAdjoint
@[expose] public section
namespace RKResearch.Certified.Graded.DenseLift
open Polynomial Matrix
open scoped Polynomial Matrix
noncomputable section

variable {R : Type*} [CommRing R]
variable {η ι : Type*} [Fintype η] [Fintype ι]

theorem stepAgree_sum {k : ℕ} (P Q : ι→R[X]) (h : ∀ i, Agree k (P i) (Q i)) :
    Agree k (∑ i,P i) (∑ i,Q i) := by
  intro m hm
  simp only [finsetSum_coeff]
  exact Finset.sum_congr rfl fun i _=>h i m hm

/-- Discrete transposition of a linear tableau program. Both equations
may have residuals vanishing through the target step order. This
abstract identity does not need triangularity, which is needed only
to execute the two programs in opposite chronological directions. -/
theorem discrete_adjoint (k : ℕ) (M : ι→Matrix η η R[X]) (B : Matrix ι ι R[X])
    (v : η→R[X]) (z q a : η→ι→R[X])
    (hq : ∀ i s, Agree k (q i s) (∑ j,M s j i*(v j+∑ t,B s t*q j t)))
    (ha : ∀ i s, Agree k (a i s) (∑ j,M s i j*(z j s+∑ t,B t s*a j t))) :
    Agree k (∑ s,∑ i,q i s*z i s) (∑ s,∑ i,v i*a i s) := by
  let U := fun i s=>v i+∑ t,B s t*q i t
  let Z := fun i s=>z i s+∑ t,B t s*a i t
  have H (s : ι) : Agree k (∑ i,q i s*Z i s) (∑ i,U i s*a i s) := by
    apply (stepAgree_sum _ _ (fun i=>(hq i s).mul (agree_refl k (Z i s)))).trans
    have he : (∑ i, (∑ j,M s j i*U j s)*Z i s)=∑ j,U j s*(∑ i,M s j i*Z i s) := by
      simp only [Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro i hi
      ring
    change Agree k (∑ i, (∑ j,M s j i*U j s)*Z i s) _
    rw [he]
    exact stepAgree_sum _ _ (fun i=>(agree_refl k (U i s)).mul (ha i s).symm)
  have h := stepAgree_sum _ _ H
  have hb : (∑ s,∑ i,q i s*(∑ t,B t s*a i t)) =
      ∑ s,∑ i,(∑ t,B s t*q i t)*a i s := by
    simp only [Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s hs
    apply Finset.sum_congr rfl
    intro t ht
    ring
  dsimp [U,Z] at h
  simp only [mul_add,add_mul,Finset.sum_add_distrib] at h
  rw [hb] at h
  intro m hm
  have e := h m hm
  simpa [coeff_add] using e
end
end RKResearch.Certified.Graded.DenseLift
