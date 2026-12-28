module

public import RKCert.ReviewedNative.Chronological.DenseGrade

@[expose] public section

namespace RKResearch.Certified.Graded.DenseLift

open Polynomial RKResearch FiniteRootedTree Matrix
open scoped Polynomial FiniteRootedTree Matrix
noncomputable section

abbrev GradeTrees (p : ℕ) := {t : FiniteRootedTree // t.order ≤ p}

/-- Extend the finite set of coordinates by zero. -/
def extend {S : Type*} [Zero S] (p : ℕ) (y : GradeTrees p→S) (t : FiniteRootedTree) : S :=
  if h : (t.order : ℕ)≤p then y ⟨t,h⟩ else 0

section Differential
variable {S : Type*} [CommRing S]

theorem extend_add (p : ℕ) (y z : GradeTrees p→S) :
    extend p (y+z)=extend p y+extend p z := by
  funext t
  by_cases h : (t.order : ℕ)≤p <;> simp [extend,h]

theorem extend_smul (p : ℕ) (a : S) (y : GradeTrees p→S) :
    extend p (a•y)=a•extend p y := by
  funext t
  by_cases h : (t.order : ℕ)≤p <;> simp [extend,h]

theorem differential_congr_below (t : FiniteRootedTree) (y z u v : FiniteRootedTree→S)
    (hy : ∀ r : FiniteRootedTree, (r.order : ℕ)<t.order → y r=u r)
    (hz : ∀ r : FiniteRootedTree, (r.order : ℕ)<t.order → z r=v r) :
    TreeCoordinate.differential y z t=TreeCoordinate.differential u v t := by
  induction t with
  | leaf => rfl
  | butcherProduct t r ht hr =>
    have ht' : (t.order : ℕ)<(t ◂ r).order := by
      simp only [order,PNat.add_coe]; have := r.order.pos; omega
    have hr' : (r.order : ℕ)<(t ◂ r).order := by
      simp only [order,PNat.add_coe]; have := t.order.pos; omega
    have hyt (a : FiniteRootedTree) (ha : (a.order : ℕ)<t.order) := hy a (ha.trans ht')
    have hzt (a : FiniteRootedTree) (ha : (a.order : ℕ)<t.order) := hz a (ha.trans ht')
    rw [TreeCoordinate.differential,TreeCoordinate.differential,
      ht hyt hzt,TreeCoordinate.field_congr_below t y u hyt,hy r hr',hz r hr']

/-- Finite coordinate derivative is a genuine linear map. -/
def restrictedDifferential (p : ℕ) (y : GradeTrees p→S) :
    (GradeTrees p→S) →ₗ[S] (GradeTrees p→S) where
  toFun z t := TreeCoordinate.differential (extend p y) (extend p z) t.val
  map_add' z w := by
    funext t
    rw [extend_add,TreeCoordinate.differential_add]
    rfl
  map_smul' a z := by
    funext t
    rw [extend_smul,TreeCoordinate.differential_smul]
    rfl

theorem restrictedDifferential_extend (p : ℕ) (y z : FiniteRootedTree→S)
    (t : GradeTrees p) :
    restrictedDifferential p (fun u => y u.val) (fun u => z u.val) t =
      TreeCoordinate.differential y z t.val := by
  apply differential_congr_below
  · intro u hu
    simp [extend,show (u.order : ℕ)≤p from hu.le.trans t.property]
  · intro u hu
    simp [extend,show (u.order : ℕ)≤p from hu.le.trans t.property]

/-- The actual finite Jacobian assembled from basis directions. -/
def jacobian (p : ℕ) (y : GradeTrees p→S) :
    Matrix (GradeTrees p) (GradeTrees p) S :=
  letI := TreeCoordinate.finiteGrades p
  letI := Classical.decEq (GradeTrees p)
  LinearMap.toMatrix' (restrictedDifferential p y)

theorem jacobian_action (p : ℕ) (y z : GradeTrees p→S) :
    letI := TreeCoordinate.finiteGrades p
    (jacobian p y).mulVec z=restrictedDifferential p y z := by
  letI := TreeCoordinate.finiteGrades p
  letI : DecidableEq (GradeTrees p) := Classical.decEq _
  unfold jacobian
  rw [LinearMap.toMatrix'_mulVec]

def basisDirection (p : ℕ) (j : GradeTrees p) : GradeTrees p→S := by
  letI : DecidableEq (GradeTrees p) := Classical.decEq _
  exact Pi.single j 1

theorem jacobian_entry (p : ℕ) (y : GradeTrees p→S) (i j : GradeTrees p) :
    jacobian p y i j=restrictedDifferential p y (basisDirection p j) i := by
  letI := TreeCoordinate.finiteGrades p
  letI : DecidableEq (GradeTrees p) := Classical.decEq _
  unfold jacobian basisDirection
  rw [LinearMap.toMatrix'_apply]

/-- Taylor remainder over any ideal, now in the finite-dimensional
coordinate space of the universal tree polynomial field. -/
theorem restrictedTaylor (p : ℕ) (I : Ideal S) (y z : GradeTrees p→S)
    (hz : ∀ t, z t∈I) (t : GradeTrees p) :
    TreeCoordinate.restrictedField p (y+z) t-TreeCoordinate.restrictedField p y t-
      restrictedDifferential p y z t ∈ I*I := by
  have he (u : FiniteRootedTree) : extend p z u∈I := by
    unfold extend
    split
    · exact hz _
    · exact I.zero_mem
  change TreeCoordinate.field (extend p (y+z)) t.val-TreeCoordinate.field (extend p y) t.val-
    TreeCoordinate.differential (extend p y) (extend p z) t.val ∈ I*I
  rw [extend_add]
  exact TreeCoordinate.field_taylor I (extend p y) (extend p z) he t.val

end Differential

variable {K : Type*} [Field K]

theorem extend_graded (p : ℕ) (y : GradeTrees p→Bivar K) (hy : ∀ t, TimeGraded (y t))
    (t : FiniteRootedTree) : TimeGraded (extend p y t) := by
  unfold extend
  split
  · exact hy _
  · exact graded_zero

theorem jacobian_graded (p : ℕ) (y : GradeTrees p→Bivar K) (hy : ∀ t, TimeGraded (y t))
    (i j : GradeTrees p) : TimeGraded (jacobian p y i j) := by
  letI : DecidableEq (GradeTrees p) := Classical.decEq _
  rw [jacobian_entry]
  apply graded_differential
  · exact extend_graded p y hy
  · apply extend_graded
    intro t
    by_cases h : t=j
    · subst t; simpa [basisDirection] using (graded_one (K:=K))
    · simpa [basisDirection,Pi.single_eq_of_ne h] using (graded_zero (K:=K))

theorem jacobian_rhs_graded (p : ℕ) (y : GradeTrees p→Bivar K) (hy : ∀ t, TimeGraded (y t))
    (i j : GradeTrees p) :
    (Polynomial.X*jacobian p y i j).coeff 0=0 ∧
      ∀ m, ((Polynomial.X*jacobian p y i j).coeff (m+1)).natDegree≤m :=
  graded_rhs (jacobian_graded p y hy i j)

end
end RKResearch.Certified.Graded.DenseLift
