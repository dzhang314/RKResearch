module

public import RKCert.ReviewedNative.GradedProducts
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace RKResearch.Certified.Graded
open RKResearch
open scoped BigOperators Matrix

section Ring
variable {I R : Type*} [Fintype I] [CommRing R]
variable {A : Matrix I I R} {b : I → R} {p : ℕ}

/-- Replacing either factor by a homogeneous defect of the same grade
changes a rooted product by a homogeneous defect, without comparing
the individual tree expansions of the two products. -/
theorem product_difference_pure (o : HasOrder p A b)
    {m n : ℕ} (pm : m+1≤p) (pn : n+1≤p)
    {u₀ u v₀ v : I→R} (uGrade : u₀∈treeSpace A m) (vGrade : v∈treeSpace A n)
    (uPure : u-u₀∈zeroSpace A m) (vPure : v-v₀∈zeroSpace A n) :
    u*v-u₀*v₀∈zeroSpace A (m+n) := by
  have a := zeroSpace_mul_treeSpace o pn uPure vGrade
  have c := zeroSpace_mul_treeSpace o pm vPure uGrade
  have cc : (v-v₀)*u₀∈zeroSpace A (m+n) := by
    rwa [Nat.add_comm] at c
  have e : u*v-u₀*v₀=(u-u₀)*v+(v-v₀)*u₀ := by ring
  rw [e]
  exact (zeroSpace A (m+n)).add_mem a cc

/-- An actual nonzero elementary weight supported on one coordinate
makes that individual coefficient of the output row nonzero. -/
theorem weight_ne_of_supported_column {i : I} {v : I → R}
    (off : ∀ j, j≠i → v j=0) (paid : probe A b 0 v≠0) : b i≠0 := by
  classical
  intro zero
  apply paid
  rw [probe,row_apply,dotProduct]
  apply Finset.sum_eq_zero
  intro j _
  by_cases e : j=i
  · subst j
    simp [zero]
  · simp [off j e]

end Ring

section Scalar
variable {K : Type*} [Field K]

/-- The two coordinate divided differences of
L(x)−A(x)z−F(x)z² at a pair of common zeroes. -/
theorem pair_divided_difference_row
    (x y z w L L₀ A A₀ F F₀ dL dA dF : K)
    (l : (x-y)*dL=L-L₀) (a : (x-y)*dA=A-A₀) (f : (x-y)*dF=F-F₀)
    (atX : L=z*(A+F*z)) (atY : L₀=w*(A₀+F₀*w)) :
    (x-y)*(dL-z*dA-z^2*dF)+(z-w)*(-A₀-F₀*(z+w))=0 := by
  linear_combination l-z*a-z^2*f+atX-atY

/-- The same defect divided difference, expressed with the scalar
trace and the actual nonzero defect at the stage being separated. -/
theorem pair_divided_difference_col
    (L₀ A₀ F₀ z w : K) (wLive : w≠0) (atY : L₀=w*(A₀+F₀*w)) :
    -L₀/w-F₀*z=-A₀-F₀*(z+w) := by
  have h : L₀/w=A₀+F₀*w := (div_eq_iff wLive).mpr (by rw [atY]; ring)
  rw [neg_div,h]
  ring

/-- Two linear rows killing a nonzero coordinate displacement have
zero determinant. Either displacement may vanish individually. -/
theorem separated_pair_determinant_zero
    {x z uₓ u_z vₓ v_z : K} (different : x≠0 ∨ z≠0)
    (u : x*uₓ+z*u_z=0) (v : x*vₓ+z*v_z=0) :
    uₓ*v_z-vₓ*u_z=0 := by
  rcases different with xLive | zLive
  · have h : x*(uₓ*v_z-vₓ*u_z)=0 := by linear_combination v_z*u-u_z*v
    exact (mul_eq_zero.mp h).resolve_left xLive
  · have h : z*(uₓ*v_z-vₓ*u_z)=0 := by linear_combination uₓ*v-vₓ*u
    exact (mul_eq_zero.mp h).resolve_left zLive

end Scalar
end RKResearch.Certified.Graded
