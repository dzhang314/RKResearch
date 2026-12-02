module

public import ERKAffineSimilarityProfiles

@[expose] public section

/-! # Literal strict affine similarity of an ordered physical pair -/
namespace RKResearch.Certified.Graded
open RKResearch Reverse FiniteRootedTree
open scoped Matrix FiniteRootedTree

noncomputable section
variable {K : Type*} [Field K] {n : ℕ}

/-- Genuine matrix conjugation by a single physical coordinate mix;
the diagonal is not permitted to be reordered. -/
def affineConjugate (A : Matrix (Fin n) (Fin n) K) (a d : Fin n) (μ : K) :
    Matrix (Fin n) (Fin n) K :=
  LinearMap.toMatrix' ((affineCoordinateMix a d μ).comp
    ((mat A).comp (affineCoordinateMix a d μ⁻¹)))

theorem affineConjugate_mulVec (A : Matrix (Fin n) (Fin n) K) (a d : Fin n)
    (μ : K) (v : Fin n → K) :
    mat (affineConjugate A a d μ) v=
      affineCoordinateMix a d μ (mat A (affineCoordinateMix a d μ⁻¹ v)) := by
  change Matrix.toLin' (LinearMap.toMatrix' _) v = _
  simp only [Matrix.toLin'_toMatrix',LinearMap.comp_apply]

/-- Lower triangular coordinate changes in the literal direction a<d
preserve strict explicitness. No same-clock condition is needed for
the strictness itself. -/
theorem affineConjugate_strict
    {A : Matrix (Fin n) (Fin n) K} {a d : Fin n} (ad : a≤d) (μ : K)
    (strict : ∀ i j, i≤j → A i j=0) :
    ∀ i j, i≤j → affineConjugate A a d μ i j=0 := by
  classical
  intro i j ij
  let delta : Fin n → K := Pi.single j 1
  let u : Fin n → K := affineCoordinateMix a d μ⁻¹ delta
  have raw (k : Fin n) (kj : k<j) : u k=0 := by
    by_cases e : k=d
    · subst k
      have aj : a<j := lt_of_le_of_lt ad kj
      have zA : delta a=0 := by simp [delta,ne_of_lt aj]
      have zD : delta d=0 := by simp [delta,ne_of_lt kj]
      simp only [u,affineCoordinateMix_at,zA,zD,sub_self,mul_zero,add_zero]
    · rw [show u k=affineCoordinateMix a d μ⁻¹ delta k from rfl,
        affineCoordinateMix_off a d μ⁻¹ _ e]
      simp [delta,ne_of_lt kj]
  have zero (k : Fin n) (kj : k≤j) : mat A u k=0 := by
    change (∑ m, A k m*u m)=0
    apply Finset.sum_eq_zero
    intro m _
    by_cases km : k≤m
    · rw [strict k m km,zero_mul]
    · rw [raw m (lt_of_lt_of_le (lt_of_not_ge km) kj),mul_zero]
  rw [affineConjugate,LinearMap.toMatrix'_apply]
  change affineCoordinateMix a d μ (mat A u) i=0
  by_cases e : i=d
  · subst i
    rw [affineCoordinateMix_at,zero a (ad.trans ij),zero d ij,sub_self,mul_zero,add_zero]
  · rw [affineCoordinateMix_off a d μ _ e]
    exact zero i ij

theorem affineConjugate_intertwines
    {A : Matrix (Fin n) (Fin n) K} {a d : Fin n} (ad : a≠d) {μ : K} (nz : μ≠0)
    (v : Fin n → K) :
    mat (affineConjugate A a d μ) (affineCoordinateMix a d μ v)=
      affineCoordinateMix a d μ (mat A v) := by
  rw [affineConjugate_mulVec,affineCoordinateMix_inverse_left a d ad μ nz]

/-- When the two physical clock values agree, the genuine unchanged
clock of the whole transformed tableau is that of the original one. -/
theorem affineConjugate_clock
    {A : Matrix (Fin n) (Fin n) K} {a d : Fin n} (ad : a≠d) {μ : K} (nz : μ≠0)
    (same : nodes A a=nodes A d) :
    nodes (affineConjugate A a d μ)=nodes A := by
  have h := affineConjugate_intertwines (A:=A) ad nz (1 : Fin n → K)
  rw [affineCoordinateMix_one] at h
  change nodes (affineConjugate A a d μ)=affineCoordinateMix a d μ (nodes A) at h
  rw [h]
  funext i
  by_cases e : i=d
  · subst i
    rw [affineCoordinateMix_at,same,sub_self,mul_zero,add_zero]
  · exact affineCoordinateMix_off a d μ _ e

/-- The literal strictly conjugated matrix transports every genuine
tree through twice the matched anchor tree size. -/
theorem affineConjugate_tree_transport
    {A : Matrix (Fin n) (Fin n) K} {a d : Fin n} (ad : a≠d) {μ : K} (nz : μ≠0)
    (q : ℕ) (matched : ∀ t : FiniteRootedTree,(t.order : ℕ)≤q → Φ t A a=Φ t A d)
    (t : FiniteRootedTree) (ht : (t.order : ℕ)≤2*q) :
    Φ t (affineConjugate A a d μ)=affineCoordinateMix a d μ (Φ t A) :=
  affine_similarity_tree_transport (affineConjugate_intertwines ad nz) q matched t ht

#print axioms affineConjugate_strict
#print axioms affineConjugate_intertwines
#print axioms affineConjugate_clock
#print axioms affineConjugate_tree_transport

end
end RKResearch.Certified.Graded
