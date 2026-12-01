module
public import RKCert.ReviewedNative.ERKProfileCompression

@[expose] public section
namespace RKResearch.Certified.Graded

open RKResearch FiniteRootedTree
open scoped Matrix FiniteRootedTree

variable {K : Type*} [Field K] {s n q : ℕ}

/-- Aggregate all original incoming coefficients in one chosen
representative's fibre. Retained slots are a separate chronological map. -/
def trackedProfileGather (f : Fin s→Fin n) (w : Fin s→K) (k : Fin n) : K :=
  ∑ j : Fin s with f j=k, w j

def trackedProfileMatrix (A : Matrix (Fin s) (Fin s) K) (e : Fin n→Fin s)
    (f : Fin s→Fin n) : Matrix (Fin n) (Fin n) K :=
  fun i j=>trackedProfileGather f (A (e i)) j

theorem tracked_profile_gather_pair (f : Fin s→Fin n) (w : Fin s→K) (v : Fin n→K) :
    (∑ k : Fin n,trackedProfileGather f w k*v k)=∑ j : Fin s,w j*v (f j) := by
  rw [← Finset.sum_fiberwise_of_maps_to
    (fun k (_ : k ∈ (Finset.univ : Finset (Fin s))) => Finset.mem_univ (f k))
    (fun k => w k*v (f k))]
  apply Finset.sum_congr rfl
  intro k _
  rw [trackedProfileGather,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [(Finset.mem_filter.mp hj).2]

theorem tracked_profile_matrix_strict {A : Matrix (Fin s) (Fin s) K}
    (strict : ∀ i j,i≤j → A i j=0) {e : Fin n→Fin s} {f : Fin s→Fin n}
    (mono : Monotone e) (first : ∀ j,e (f j)≤j) :
    ∀ i j,i≤j → trackedProfileMatrix A e f i j=0 := by
  intro i j ij
  change (∑ k : Fin s with f k=j,A (e i) k)=0
  apply Finset.sum_eq_zero
  intro k hk
  have h := first k
  rw [(Finset.mem_filter.mp hk).2] at h
  exact strict _ _ ((mono ij).trans h)

theorem Φ_tracked_profileMatrix (A : Matrix (Fin s) (Fin s) K)
    (e : Fin n→Fin s) (f : Fin s→Fin n)
    (profiles : ∀ (j : Fin s) (t : FiniteRootedTree),(t.order:ℕ)≤q → Φ t A (e (f j))=Φ t A j)
    (t : FiniteRootedTree) (paid : (t.order:ℕ)≤q) :
    Φ t (trackedProfileMatrix A e f)=Φ t A ∘ e := by
  induction t with
  | leaf => rfl
  | butcherProduct t u ht hu =>
    have htq : (t.order:ℕ)≤q := by simp only [order,PNat.add_coe] at paid; omega
    have huq : (u.order:ℕ)≤q := by simp only [order,PNat.add_coe] at paid; omega
    rw [Φ,Φ,ht htq,hu huq]
    ext i
    simp only [Pi.mul_apply,Function.comp_apply]
    congr 1
    rw [Matrix.mulVec_apply_eq_sum,Matrix.mulVec_apply_eq_sum]
    change (∑ k : Fin n,trackedProfileGather f (A (e i)) k*(Φ u A ∘ e) k)=_
    rw [tracked_profile_gather_pair]
    exact Finset.sum_congr rfl fun j _=>congrArg (A (e i) j * ·) (profiles j u huq)

theorem tracked_profile_hasOrder {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K}
    (e : Fin n→Fin s) (f : Fin s→Fin n) (ho : HasOrder q A b)
    (profiles : ∀ (j : Fin s) (t : FiniteRootedTree),(t.order:ℕ)≤q → Φ t A (e (f j))=Φ t A j) :
    HasOrder q (trackedProfileMatrix A e f) (trackedProfileGather f b) := by
  intro t ht
  have ins : trackedProfileGather f b ⬝ᵥ Φ t (trackedProfileMatrix A e f)=b ⬝ᵥ Φ t A := by
    rw [Φ_tracked_profileMatrix A e f profiles t ht,dotProduct,dotProduct,tracked_profile_gather_pair]
    exact Finset.sum_congr rfl fun j _=>congrArg (b j * ·) (profiles j t ht)
  rw [ins]
  exact ho t ht

theorem tracked_profile_nodes (A : Matrix (Fin s) (Fin s) K)
    (e : Fin n→Fin s) (f : Fin s→Fin n) (i : Fin n) :
    nodes (trackedProfileMatrix A e f) i=nodes A (e i) := by
  change (∑ k : Fin n,trackedProfileGather f (A (e i)) k*(1:Fin n→K) k)=
    ∑ j : Fin s,A (e i) j*(1:Fin s→K) j
  rw [tracked_profile_gather_pair]
  rfl

theorem tracked_profile_singleton_fibre (f : Fin s→Fin n) (w : Fin s→K)
    (i : Fin n) (j : Fin s) (single : ∀ k,f k=i ↔ k=j) :
    trackedProfileGather f w i=w j := by
  have filter : (Finset.univ.filter (fun k : Fin s=>f k=i))={j} := by
    ext k
    simp [single]
  rw [trackedProfileGather,filter,Finset.sum_singleton]

#print axioms tracked_profile_hasOrder
#print axioms tracked_profile_nodes

end RKResearch.Certified.Graded
end
