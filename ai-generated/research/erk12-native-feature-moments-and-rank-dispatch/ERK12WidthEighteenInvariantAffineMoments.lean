module

public import ERK12WidthEighteenFeatureMultipliers
public import RKFeatureMomentRestriction

@[expose] public section

/-! # Paid quadratic moments on the actual quartic feature classes -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse
open scoped Classical BigOperators

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

private theorem feature_root_one : (1 : Fin 18 → K)∈treeSpace A 9 := by
  change Φ FiniteRootedTree.leaf A∈_
  exact Φ_mem_treeSpace _ _ (by decide)

/-- The original first residual pairs to zero against each product of
true local numerical profiles, after restricting both factors and the
residual to one genuine quartic feature. No pooled quadrature weight
or later-row coincidence is required. -/
theorem actual_invariant_eigen_feature_pairing_zero
    (strict : ∀ i j, i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (stable : (annih (treeSpace A 9)).map (diag (nodes A))≤annih (treeSpace A 9))
    {x : K} (eigen : diag (nodes A) (firstSeed A b)=x • firstSeed A b)
    (j : Fin 18) {u v : Fin 18 → K} (hu : u∈treeSpace A 9) (hv : v∈treeSpace A 9) :
    let F := treeSpace A 4
    let R := profileRestrict F (profileSiteOf F j)
    row (R (firstSeed A b)) ((R u)*(R v))=0 := by
  let F := treeSpace A 4
  let I := profileIndicator F j
  let r := firstSeed A b
  let R := profileRestrict F (profileSiteOf F j)
  have mask {w : Fin 18 → K} (hw : w∈treeSpace A 9) : I*w∈treeSpace A 9 :=
    profileIndicator_mul_mem
      (actual_nonaligned_ninth_quartic_multipliers strict ho f6 nonaligned stable) j hw
  have pr : (I*u)*(I*v)∈treeSpace A 10 :=
    actual_nonaligned_ninth_eigen_products strict ho f6 nonaligned eigen _ (mask hu) _ (mask hv)
  have pay : r∈annih (treeSpace A 10) := reflectedStageRow_annih ho 10 0 (by decide)
  have eq : (I*u)*(I*v)=I*(u*v) := by
    funext i
    by_cases h : ProfileEq F i j
    · simp only [I,Pi.mul_apply,profileIndicator_of_eq h,one_mul]
    · simp only [I,Pi.mul_apply,profileIndicator_of_ne h,zero_mul]
  have mat : R (u*v)=(R u)*(R v) := rfl
  change row (R r) ((R u)*(R v))=0
  rw [←mat,←row_profileIndicator_mul_restrict F j r (u*v)]
  change row r (I*(u*v))=0
  rw [←eq]
  exact mem_annih.mp pay _ pr

/-- The first residual vanishes on an entire three-site feature of
three distinct genuine parameter phases. This is the paid
three-moment Vandermonde case, not an allegation of zero b weights. -/
theorem actual_invariant_eigen_three_feature_first_zero
    (strict : ∀ i j, i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (stable : (annih (treeSpace A 9)).map (diag (nodes A))≤annih (treeSpace A 9))
    {x : K} (eigen : diag (nodes A) (firstSeed A b)=x • firstSeed A b)
    {w : Fin 18 → K} (hw : w∈treeSpace A 9) (z : ProfileSite (treeSpace A 4))
    (size : Fintype.card (ProfileFibre (treeSpace A 4) z)=3)
    {i j k : ProfileFibre (treeSpace A 4) z}
    (ij : w i.val≠w j.val) (ik : w i.val≠w k.val) (jk : w j.val≠w k.val) :
    profileRestrict (treeSpace A 4) z (firstSeed A b)=0 := by
  obtain ⟨t,tz⟩ := profileSiteOf_surjective (treeSpace A 4) z
  subst z
  let F := treeSpace A 4
  let R := profileRestrict F (profileSiteOf F t)
  have one : R (1 : Fin 18 → K)=1 := rfl
  have paid {a d : Fin 18 → K} (ha : a∈treeSpace A 9) (hd : d∈treeSpace A 9) :
      row (R (firstSeed A b)) ((R a)*(R d))=0 :=
    actual_invariant_eigen_feature_pairing_zero strict ho f6 nonaligned stable eigen t ha hd
  have m0 : row (R (firstSeed A b)) 1=0 := by
    simpa only [one,one_mul] using paid feature_root_one feature_root_one
  have m1 : row (R (firstSeed A b)) (R w)=0 := by
    simpa only [one,one_mul] using paid feature_root_one hw
  have m2 : row (R (firstSeed A b)) ((R w)*(R w))=0 := paid hw hw
  exact three_physical_quadratic_row_zero size (i:=i) (j:=j) (k:=k) ij ik jk m0 m1 m2

#print axioms actual_invariant_eigen_feature_pairing_zero
#print axioms actual_invariant_eigen_three_feature_first_zero

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
