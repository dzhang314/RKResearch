module

public import ERK12WidthEighteenInvariantAffineFeatures
public import ERK12WidthEighteenInvariantAffineMoments
public import RKAffineFeatureDeficits
public import ERK12WidthEighteenInvariantRankDispatch

@[expose] public section

/-! # Exact guarded rank-three feature alternatives after native alignment -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module
open scoped Classical BigOperators

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

abbrev QuarticFeature (A : Matrix (Fin 18) (Fin 18) K) := ProfileSite (treeSpace A 4)
abbrev QuarticSites (A : Matrix (Fin 18) (Fin 18) K) (x : QuarticFeature A) :=
  ProfileFibre (treeSpace A 4) x
abbrev QuarticLabel (A : Matrix (Fin 18) (Fin 18) K) (i : Fin 18) : QuarticFeature A :=
  profileSiteOf (treeSpace A 4) i
abbrev QuarticLocalNine (A : Matrix (Fin 18) (Fin 18) K) (x : QuarticFeature A) :=
  profileColumns (treeSpace A 4) (treeSpace A 9) x

def ThreeFeaturePhases (A : Matrix (Fin 18) (Fin 18) K) (w : Fin 18 → K)
    (x : QuarticFeature A) : Prop :=
  ∃ i j k : QuarticSites A x, w i.val≠w j.val ∧ w i.val≠w k.val ∧ w j.val≠w k.val

/-- Exact support alternatives before any literal chronology argument.
With two deficient features the first residual lives on the algebraic
one; the three-site nonalgebraic feature has no first residual. -/
def InvariantQuarticAffineSupport (A : Matrix (Fin 18) (Fin 18) K)
    (b w : Fin 18 → K) : Prop :=
  ∃ x : QuarticFeature A, ThreeFeaturePhases A w x ∧
    ((Fintype.card (QuarticSites A x)=4 ∧
      (∀ y≠x, QuarticLocalNine A y=⊤) ∧
      ∀ i : Fin 18, QuarticLabel A i≠x → firstSeed A b i=0) ∨
     (Fintype.card (QuarticSites A x)=3 ∧ ∃ y≠x,
      profileDeficit (treeSpace A 4) (treeSpace A 9) y=1 ∧
      (∀ z≠x, z≠y → QuarticLocalNine A z=⊤) ∧
      (∀ u∈QuarticLocalNine A y, ∀ v∈QuarticLocalNine A y, u*v∈QuarticLocalNine A y) ∧
      ∀ i : Fin 18, QuarticLabel A i≠y → firstSeed A b i=0))

omit [CharZero K] in
private theorem of_restricted_zero {z : QuarticFeature A}
    {i : Fin 18} (iz : QuarticLabel A i=z) (r : Fin 18 → K)
    (zero : profileRestrict (treeSpace A 4) z r=0) : r i=0 := by
  let j : QuarticSites A z := ⟨i,iz⟩
  simpa only [profileRestrict,LinearMap.funLeft_apply,Pi.zero_apply,j] using congrFun zero j

/-- The true rank-three original tableau either already admits native
coordinate alignment, or has exactly one of the guarded affine support shapes.
No affine edit or numerical width exclusion is asserted by this endpoint. -/
theorem actual_invariant_rank_three_aligns_or_affine_support
    (floor : ∀ (T : Matrix (Fin 16) (Fin 16) K) (w : Fin 16 → K),
      (∀ i j, i≤j → T i j=0) → HasOrder 11 T w → False)
    (strict : ∀ i j, i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f4 : WidthPureRank A 4=3) (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (stable : (annih (treeSpace A 9)).map (diag (nodes A))≤annih (treeSpace A 9))
    {a : K} (eigen : diag (nodes A) (firstSeed A b)=a • firstSeed A b) :
    (∃ (T : Matrix (Fin 18) (Fin 18) K) (v : Fin 18 → K),
      (∀ i j, i≤j → T i j=0) ∧ HasOrder 12 T v ∧ firstSeed T v=0) ∨
    ∃ w∈treeSpace A 5,
      (∀ x : QuarticFeature A, QuarticLocalNine A x=
        affineColumns (profileRestrict (treeSpace A 4) x w)) ∧
      InvariantQuarticAffineSupport A b w := by
  let F := treeSpace A 4
  let E := treeSpace A 9
  let r := firstSeed A b
  obtain ⟨w,hw,aff⟩ := actual_quartic_three_feature_affine strict ho f4 f6 nonaligned
  have w9 : w∈E := treeSpace_mono A (by decide : 5≤9) hw
  have two : (∑ x : ProfileSite F,profileDeficit F E x)=2 :=
    actual_invariant_quartic_feature_deficits strict ho f6 nonaligned stable
  have mask (i : Fin 18) (v : Fin 18 → K) (hv : v∈E) : profileIndicator F i*v∈E :=
    profileIndicator_mul_mem (actual_nonaligned_ninth_quartic_multipliers strict ho f6 nonaligned stable) i hv
  have paid : r∈annih E := reflectedStageRow_annih ho 9 0 (by decide)
  rcases affine_profile_codim_two_classification aff two with closed|⟨x,phases,chart⟩
  · exact Or.inl (actual_minimum_coordinate_grade_nine_aligns floor strict ho f6
      (actual_invariant_feature_algebras_join strict ho f6 nonaligned stable closed))
  refine Or.inr ⟨w,hw,aff,x,phases,?_⟩
  rcases chart with ⟨size,out⟩|⟨size,y,yx,dy,out⟩
  · exact Or.inl ⟨size,out,fun i off=>ann_zero_at_full_feature mask (out _ off) paid⟩
  · have vanish {z : QuarticFeature A} (three : Fintype.card (QuarticSites A z)=3)
        (h : ThreeFeaturePhases A w z) : profileRestrict F z r=0 := by
      obtain ⟨i,j,k,ij,ik,jk⟩ := h
      exact actual_invariant_eigen_three_feature_first_zero
        strict ho f6 nonaligned stable eigen w9 z three ij ik jk
    have hX := vanish size phases
    have supportY (i : Fin 18) (off : QuarticLabel A i≠y) : r i=0 := by
      by_cases ix : QuarticLabel A i=x
      · exact of_restricted_zero ix r hX
      · exact ann_zero_at_full_feature mask (out _ ix off) paid
    have algebraY : ∀ u∈QuarticLocalNine A y, ∀ v∈QuarticLocalNine A y,
        u*v∈QuarticLocalNine A y := by
      by_contra bad
      have afBad : ¬(∀ u∈affineColumns (profileRestrict F y w),
          ∀ v∈affineColumns (profileRestrict F y w),
            u*v∈affineColumns (profileRestrict F y w)) := by
        rwa [←aff y]
      obtain ⟨i,j,k,ij,ik,jk⟩ := three_values_of_affine_not_mul_closed afBad
      have rankY : finrank K (QuarticLocalNine A y)=2 := by
        change finrank K (profileColumns (treeSpace A 4) (treeSpace A 9) y)=2
        rw [aff y]
        exact finrank_affineColumns_eq_two ij
      have sizeY : Fintype.card (QuarticSites A y)=3 := by
        change Fintype.card (QuarticSites A y)-finrank K (QuarticLocalNine A y)=1 at dy
        rw [rankY] at dy
        omega
      have hY := vanish sizeY ⟨i,j,k,ij,ik,jk⟩
      apply nonaligned
      funext l
      by_cases ly : QuarticLabel A l=y
      · exact of_restricted_zero ly r hY
      · exact supportY l ly
    exact Or.inr ⟨size,y,yx,dy,out,algebraY,supportY⟩

#print axioms actual_invariant_rank_three_aligns_or_affine_support

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
