module

public import RKAffineCoordinateRoom
public import RKProfileMultiplierSplit

@[expose] public section

/-! # Reading exact weighted moments of physical feature restrictions -/
namespace RKResearch.Certified.Graded
open Reverse
open scoped Matrix Classical BigOperators

noncomputable section
variable {K : Type*} [Field K] {n : ℕ}

/-- Restricting the original physical row and column to the same feature
is exactly pairing with the literal zero-extended feature mask. -/
theorem row_profileIndicator_mul_restrict
    (F : Submodule K (Fin n → K)) (i : Fin n) (r v : Fin n → K) :
    row r (profileIndicator F i*v)=
      row (profileRestrict F (profileSiteOf F i) r) (profileRestrict F (profileSiteOf F i) v) := by
  classical
  simp only [row_apply,dotProduct,Pi.mul_apply,profileRestrict,LinearMap.funLeft_apply]
  calc
    (∑ j : Fin n, r j*(profileIndicator F i j*v j)) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n=>profileSiteOf F j=profileSiteOf F i),r j*v j := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : profileSiteOf F j=profileSiteOf F i
      · simp [h,profileIndicator_of_eq (profileSiteOf_eq_iff.mp h)]
      · simp [h,profileIndicator_of_ne (fun same=>h (profileSiteOf_eq_iff.mpr same))]
    _ = ∑ j : ProfileFibre F (profileSiteOf F i), r j.val*v j.val :=
      Finset.sum_subtype (p:=fun j : Fin n=>profileSiteOf F j=profileSiteOf F i)
        (F:=inferInstance) (Finset.univ.filter fun j=>profileSiteOf F j=profileSiteOf F i)
        (fun _=>by simp) (fun j=>r j*v j)

/-- A full physical feature has no coefficient in any original
annihilator row, not merely in the first residual. -/
theorem ann_zero_at_full_feature {F X : Submodule K (Fin n → K)}
    (mask : ∀ i : Fin n, ∀ v∈X, profileIndicator F i*v∈X)
    {i : Fin n} (full : profileColumns F X (profileSiteOf F i)=⊤)
    {r : Fin n → K} (hr : r∈annih X) : r i=0 := by
  classical
  have h : coordinate (K:=K) i∈X := by
    apply (mem_profileColumns_iff mask).mpr
    intro x
    by_cases e : x=profileSiteOf F i
    · subst x
      rw [full]
      exact Submodule.mem_top
    · have z : profileRestrict F x (coordinate (K:=K) i)=0 := by
        funext j
        have ne : j.val≠i := by
          intro q
          apply e
          simpa only [q] using j.property.symm
        simp [profileRestrict,LinearMap.funLeft_apply,coordinate,Pi.single_apply,ne,Ne.symm ne]
      rw [z]
      exact (profileColumns F X x).zero_mem
  simpa only [row_coordinate] using mem_annih.mp hr _ h

variable {ι : Type*} [Fintype ι]

private theorem three_physical_cover (size : Fintype.card ι=3)
    {i j k : ι} (ij : i≠j) (ik : i≠k) (jk : j≠k) (t : ι) :
    t=i ∨ t=j ∨ t=k := by
  classical
  let S : Finset ι := {i,j,k}
  have c : S.card=3 := by
    change (insert i (insert j {k}) : Finset ι).card=3
    rw [Finset.card_insert_of_notMem (by simp [ij,ik]),
      Finset.card_insert_of_notMem (by simp [jk])]
    simp
  have e : S=Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [c,Finset.card_univ,size])
  have mem : t∈S := e.symm ▸ Finset.mem_univ t
  simpa only [S,Finset.mem_insert,Finset.mem_singleton] using mem

/-- The three actual values on a three-site nonalgebraic feature
make any localized row satisfying the first three moments vanish. -/
theorem three_physical_quadratic_row_zero {w r : ι → K}
    (size : Fintype.card ι=3) {i j k : ι}
    (ij : w i≠w j) (ik : w i≠w k) (jk : w j≠w k)
    (m0 : row r (1 : ι → K)=0) (m1 : row r w=0) (m2 : row r (w*w)=0) :
    r=0 := by
  have atOne (a b c : ι) (ab : w a≠w b) (ac : w a≠w c) (bc : w b≠w c) : r a=0 := by
    apply row_zero_at_of_quadratic_moments m0 m1 m2 a (w b) (w c) ab ac
    intro t ne
    rcases three_physical_cover size
      (fun h=>ab (congrArg w h)) (fun h=>ac (congrArg w h)) (fun h=>bc (congrArg w h)) t
      with h|h|h
    · exact (ne h).elim
    · exact Or.inl (congrArg w h)
    · exact Or.inr (congrArg w h)
  funext t
  rcases three_physical_cover size
    (fun h=>ij (congrArg w h)) (fun h=>ik (congrArg w h)) (fun h=>jk (congrArg w h)) t
    with h|h|h
  · rw [h]; exact atOne i j k ij ik jk
  · rw [h]; exact atOne j i k ij.symm jk ik
  · rw [h]; exact atOne k i j ik.symm jk.symm ij

#print axioms row_profileIndicator_mul_restrict
#print axioms ann_zero_at_full_feature
#print axioms three_physical_quadratic_row_zero

end
end RKResearch.Certified.Graded
