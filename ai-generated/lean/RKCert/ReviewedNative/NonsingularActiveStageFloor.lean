module

public import RKCert.ReviewedNative.TreeOrderAncestorRestriction
public import RKCert.ReviewedNative.TreeOrderEquiv
public import RKCert.ReviewedNative.NonsingularDIRKQuadraticFloor
public import Mathlib.Data.Finset.Sort
public import Mathlib.Logic.Relation

@[expose] public section

/-! The usual nonsingular floor counts the ancestors of individually
nonzero outputs, not only the number of displayed physical stages. -/
namespace RKResearch.Certified.NonsingularActiveStageFloor
open TreeOrderAncestorRestriction
open scoped Matrix BigOperators

variable {s p : ℕ} {R : Type*}

def Active [Zero R] (A : Matrix (Fin s) (Fin s) R) (b : Fin s → R) (j : Fin s) : Prop :=
  ∃ i, b i≠0 ∧ Relation.ReflTransGen (fun v w:Fin s=>v<w ∧ A w v≠0) j i

noncomputable def activeSet [Zero R] (A : Matrix (Fin s) (Fin s) R) (b : Fin s → R) : Finset (Fin s) := by
  classical
  exact Finset.univ.filter (Active A b)

@[simp] theorem mem_activeSet [Zero R] (A : Matrix (Fin s) (Fin s) R) (b : Fin s → R) (i : Fin s) :
    i∈activeSet A b ↔ Active A b i := by
  classical
  simp [activeSet]

theorem active_of_weight [Zero R] {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R} {i : Fin s}
    (hb : b i≠0) : Active A b i := ⟨i,hb,Relation.ReflTransGen.refl⟩

theorem active_of_strict_tap [Zero R] {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R} {i j : Fin s}
    (hi : Active A b i) (hji : j < i) (tap : A i j≠0) : Active A b j := by
  obtain ⟨t,ht,path⟩ := hi
  exact ⟨t,ht,Relation.ReflTransGen.head ⟨hji,tap⟩ path⟩

theorem sink_weight [Zero R] {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R} {i : Fin s}
    (hi : Active A b i) (sink : ∀ j, i<j → A j i=0) : b i≠0 := by
  obtain ⟨t,ht,path⟩ := hi
  rcases path.cases_head with eq | ⟨j,tap,_⟩
  · simpa only [eq] using ht
  · exact (tap.2 (sink j tap.1)).elim

section Restrict
variable [CommSemiring R] {A : Matrix (Fin s) (Fin s) R} {b : Fin s→R}

theorem closed (ht : A.IsLowerTriangular) : Closed A (activeSet A b) := by
  intro i hi j hj
  by_contra tap
  rcases lt_trichotomy j i with e | rfl | e
  · exact hj ((mem_activeSet ..).mpr (active_of_strict_tap ((mem_activeSet ..).mp hi) e tap))
  · exact hj hi
  · exact tap (ht e)

theorem cover : Covers b (activeSet A b) := by
  intro i hi
  by_contra h
  exact hi ((mem_activeSet ..).mpr (active_of_weight h))

/-- Any predecessor-closed finite stage set can be chronologically reindexed.
Both order directions, the true diagonal entries and the physical stage count survive. -/
theorem reindex (J : Finset (Fin s)) (ht : A.IsLowerTriangular)
    (hc : Closed A J) (hw : Covers b J) :
    ∃ e : Fin J.card ↪o Fin s, (A.submatrix e e).IsLowerTriangular ∧
      (HasOrder p (A.submatrix e e) (b∘e) ↔ HasOrder p A b) := by
  let u := J.orderIsoOfFin rfl
  let e := J.orderEmbOfFin rfl
  refine ⟨e,fun i j h=>ht (e.strictMono h),?_⟩
  exact (TreeOrderEquiv.order_iff u.toEquiv (A.submatrix (Subtype.val : J→Fin s) Subtype.val)
    (b∘Subtype.val) p).trans (order_iff J A b hc hw p)

end Restrict

theorem active_floor_field [Field R] {A : Matrix (Fin s) (Fin s) R} {b : Fin s→R}
    (ho : HasOrder p A b) (ht : A.IsLowerTriangular) (hd : ∀ i,A i i≠0) (hp : 0<p) :
    ((p+1)^2/4+1)/2 ≤ (activeSet A b).card := by
  obtain ⟨e,hT,hO⟩ := reindex (p:=p) (activeSet A b) ht (closed ht) cover
  exact (hO.mpr ho).nonsingular_quadratic_stage_floor_field hT (fun i=>hd (e i)) hp

theorem active_floor_ring [CommRing R] [Nontrivial R] {A : Matrix (Fin s) (Fin s) R} {b : Fin s→R}
    (ho : HasOrder p A b) (ht : A.IsLowerTriangular) (hd : ∀ i,IsUnit (A i i)) (hp : 0<p) :
    ((p+1)^2/4+1)/2 ≤ (activeSet A b).card := by
  obtain ⟨e,hT,hO⟩ := reindex (p:=p) (activeSet A b) ht (closed ht) cover
  exact (hO.mpr ho).nonsingular_quadratic_stage_floor hT (fun i=>hd (e i)) hp

theorem active_at_saturation [Zero R] {A : Matrix (Fin s) (Fin s) R} {b : Fin s→R}
    (enough : s ≤ (activeSet A b).card) (i : Fin s) : Active A b i := by
  have eq : activeSet A b=Finset.univ :=
    (activeSet A b).eq_univ_of_card (le_antisymm (activeSet A b).card_le_univ
      (by simpa only [Fintype.card_fin] using enough))
  apply (mem_activeSet ..).mp
  rw [eq]
  exact Finset.mem_univ _

/-- The graph-active stage assertion used by every height case at width ten.
Neither weights nor abscissae are individually assumed nonzero. -/
theorem all_ten_stage_order_eight [Field R] {A : Matrix (Fin 10) (Fin 10) R} {b : Fin 10→R}
    (ho : HasOrder 8 A b) (ht : A.IsLowerTriangular) (hd : ∀ i,A i i≠0) (i : Fin 10) :
    Active A b i :=
  active_at_saturation (active_floor_field ho ht hd (by decide)) i

end RKResearch.Certified.NonsingularActiveStageFloor
