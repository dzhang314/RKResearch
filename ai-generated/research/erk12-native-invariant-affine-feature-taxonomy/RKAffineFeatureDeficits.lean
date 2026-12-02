module

public import RKProfileMultiplierSplit
public import RKAffineCoordinateRoom

@[expose] public section

/-! # Exact codimension-two taxonomy of affine physical feature rooms -/
namespace RKResearch.Certified.Graded
open Module Reverse
open scoped Classical BigOperators

noncomputable section
variable {K : Type*} [Field K] {n : ℕ}

def profileDeficit (F X : Submodule K (Fin n → K)) (x : ProfileSite F) : ℕ :=
  Fintype.card (ProfileFibre F x)-finrank K (profileColumns F X x)

theorem profileColumns_top_of_deficit_zero {F X : Submodule K (Fin n → K)}
    {x : ProfileSite F} (zero : profileDeficit F X x=0) :
    profileColumns F X x=⊤ := by
  have r := finrank_annih (profileColumns F X x)
  unfold profileDeficit at zero
  apply Submodule.eq_of_le_of_finrank_le le_top
  rw [finrank_top,Module.finrank_fintype_fun_eq_card]
  omega

/-- Once one marked positive summand is chosen, an exact budget of two
allows only one deficit of two or exactly two deficits of one. -/
theorem sum_eq_two_at_positive {ι : Type*} [Fintype ι] (d : ι → ℕ)
    (total : ∑ i,d i=2) (x : ι) (positive : 0<d x) :
    (d x=2 ∧ ∀ y≠x, d y=0) ∨
      (d x=1 ∧ ∃ y≠x, d y=1 ∧ ∀ z≠x, z≠y → d z=0) := by
  classical
  let S : Finset ι := Finset.univ.erase x
  have addX : (∑ i∈S,d i)+d x=2 := by
    rw [show (∑ i∈S,d i)+d x=∑ i : ι,d i from
      Finset.sum_erase_add _ _ (Finset.mem_univ x)]
    exact total
  by_cases big : d x=2
  · left
    refine ⟨big,fun y ne=>?_⟩
    have one : d y≤∑ i∈S,d i := Finset.single_le_sum (f:=d) (fun i _=>Nat.zero_le (d i))
      (Finset.mem_erase.mpr ⟨ne,Finset.mem_univ y⟩ : y∈S)
    have eq : (∑ i∈S,d i)+d x=0+d x := addX.trans (by simpa only [zero_add] using big.symm)
    have z := Nat.add_right_cancel eq
    rw [z] at one
    exact Nat.eq_zero_of_le_zero one
  · right
    have small : d x=1 := by omega
    refine ⟨small,?_⟩
    have find : ∃ y∈S, d y≠0 := by
      by_contra! h
      have zz : ∑ i∈S,d i=0 := Finset.sum_eq_zero (fun y hy=>h y hy)
      omega
    obtain ⟨y,hy,hnz⟩ := find
    have yx : y≠x := (Finset.mem_erase.mp hy).1
    have one := Finset.single_le_sum (f:=d) (fun i _=>Nat.zero_le (d i)) hy
    have dy : d y=1 := by omega
    have addY := Finset.sum_erase_add S d hy
    refine ⟨y,yx,dy,fun z zx zy=>?_⟩
    have zS : z∈S := Finset.mem_erase.mpr ⟨zx,Finset.mem_univ z⟩
    have bound := Finset.single_le_sum (f:=d) (fun i _=>Nat.zero_le (d i))
      (Finset.mem_erase.mpr ⟨zy,zS⟩)
    omega

/-- A nonalgebraic feature must be affine with at least three
different parameters. It is either one four-site deficit-two feature,
or a three-site deficit-one feature plus exactly one other deficient
feature, which has deficit one. Other features are unconditionally full.
No relation between different physical labels or their weights is presumed. -/
theorem affine_profile_codim_two_classification
    {F X : Submodule K (Fin n → K)} {w : Fin n → K}
    (affine : ∀ x : ProfileSite F,
      profileColumns F X x=affineColumns (profileRestrict F x w))
    (two : ∑ x : ProfileSite F,profileDeficit F X x=2) :
    (∀ x : ProfileSite F, ∀ u∈profileColumns F X x,
      ∀ v∈profileColumns F X x, u*v∈profileColumns F X x) ∨
    ∃ x : ProfileSite F,
      (∃ i j k : ProfileFibre F x,
        profileRestrict F x w i≠profileRestrict F x w j ∧
        profileRestrict F x w i≠profileRestrict F x w k ∧
        profileRestrict F x w j≠profileRestrict F x w k) ∧
      ((Fintype.card (ProfileFibre F x)=4 ∧
        ∀ y≠x, profileColumns F X y=⊤) ∨
       (Fintype.card (ProfileFibre F x)=3 ∧ ∃ y≠x,
        profileDeficit F X y=1 ∧ ∀ z≠x, z≠y → profileColumns F X z=⊤)) := by
  classical
  by_cases closed : ∀ x : ProfileSite F, ∀ u∈profileColumns F X x,
      ∀ v∈profileColumns F X x, u*v∈profileColumns F X x
  · exact Or.inl closed
  · right
    have bad : ∃ x : ProfileSite F, ¬(∀ u∈profileColumns F X x,
        ∀ v∈profileColumns F X x, u*v∈profileColumns F X x) := by
      by_contra h
      apply closed
      intro x
      exact Classical.not_not.mp (fun hn=>h ⟨x,hn⟩)
    obtain ⟨x,bad⟩ := bad
    have affBad : ¬(∀ u∈affineColumns (profileRestrict F x w),
      ∀ v∈affineColumns (profileRestrict F x w), u*v∈affineColumns (profileRestrict F x w)) := by
      rwa [←affine x]
    obtain ⟨i,j,k,ij,ik,jk⟩ := three_values_of_affine_not_mul_closed affBad
    have dim : finrank K (profileColumns F X x)=2 :=
      (congrArg (fun N : Submodule K (ProfileFibre F x → K)=>finrank K N) (affine x)).trans
        (finrank_affineColumns_eq_two ij)
    have positive : 0<profileDeficit F X x := by
      by_contra! not
      have e := profileColumns_top_of_deficit_zero (show profileDeficit F X x=0 from by omega)
      exact bad (fun u _ v _=>by rw [e]; exact Submodule.mem_top)
    refine ⟨x,⟨i,j,k,ij,ik,jk⟩,?_⟩
    have physical (a : ℕ) (paid : 0<a) (eq : profileDeficit F X x=a) :
        Fintype.card (ProfileFibre F x)=a+2 := by
      change Fintype.card (ProfileFibre F x)-finrank K (profileColumns F X x)=a at eq
      rw [dim] at eq
      omega
    rcases sum_eq_two_at_positive _ two x positive with ⟨eq,off⟩|⟨eq,y,yx,dy,off⟩
    · exact Or.inl ⟨physical 2 (by decide) eq,fun y ne=>profileColumns_top_of_deficit_zero (off y ne)⟩
    · exact Or.inr ⟨physical 1 (by decide) eq,y,yx,dy,
        fun z zx zy=>profileColumns_top_of_deficit_zero (off z zx zy)⟩

#print axioms profileColumns_top_of_deficit_zero
#print axioms sum_eq_two_at_positive
#print axioms affine_profile_codim_two_classification

end
end RKResearch.Certified.Graded
