module

public import ERK12WidthEighteenInvariantAffineSupport
public import ERK12WidthEighteenNinthPrefixFree
public import RKLocalAlgebraObservedAlias

@[expose] public section

/-! # Literal placement of the deficient affine quartic features -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse
open scoped Classical BigOperators

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

omit [CharZero K] in
private theorem affine_feature_read (w : Fin 18 → K) (x : QuarticFeature A)
    (affine : QuarticLocalNine A x=affineColumns (profileRestrict (treeSpace A 4) x w))
    {v : Fin 18 → K} (hv : v∈treeSpace A 9) :
    ∃ a d : K, ∀ i : Fin 18, QuarticLabel A i=x → v i=a+d*w i := by
  let F := treeSpace A 4
  let R := profileRestrict F x
  have r : R v∈QuarticLocalNine A x := Submodule.mem_map_of_mem hv
  rw [affine] at r
  obtain ⟨a,d,e⟩ := mem_affineColumns_iff.mp r
  refine ⟨a,d,fun i hi=>?_⟩
  let j : QuarticSites A x := ⟨i,hi⟩
  simpa only [R,profileRestrict,LinearMap.funLeft_apply,j] using e j

private theorem early_fin_ne_of_physical_ne {i j : Fin 18}
    (hi : i.val<16) (hj : j.val<16) (ne : i≠j) :
    (⟨i.val,hi⟩ : Fin 16)≠⟨j.val,hj⟩ :=
  fun h=>ne (Fin.ext (congrArg (fun k : Fin 16=>k.val) h))

omit [CharZero K] in
private theorem zero_on_physical_prefix_of_observed
    (R : treeSpace A 9 ≃ₗ[K] (Fin 16 → K))
    (read : ∀ (v : treeSpace A 9) i, R v i=v.val (pairIn i))
    (v : Fin 18 → K) (hv : v∈treeSpace A 9) (zero : ∀ i : Fin 16, v (pairIn i)=0) :
    v=0 := by
  let u : treeSpace A 9 := ⟨v,hv⟩
  have r : R u=R 0 := by
    rw [map_zero]
    funext i
    exact (read u i).trans (zero i)
  exact congrArg Subtype.val (R.injective r)

/-- With no same-width alignment, no two of the actual retained
coordinates on one affine feature can have equal parameters. This
is from arbitrary free literal prefix observations, not chronology
permutation or cancellation of output weights. -/
theorem actual_affine_early_phases_injective
    (floor : OrdinaryElevenNoWidthSixteen K)
    (strict : ∀ i j, i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (no : ¬AlignedOrdinaryTwelveWidthEighteen K)
    (w : Fin 18 → K) (x : QuarticFeature A)
    (affine : QuarticLocalNine A x=affineColumns (profileRestrict (treeSpace A 4) x w))
    {i j : Fin 16} (ne : i≠j)
    (ix : QuarticLabel A (pairIn i)=x) (jx : QuarticLabel A (pairIn j)=x) :
    w (pairIn i)≠w (pairIn j) := by
  intro equal
  obtain ⟨R,read⟩ := actual_width_eighteen_ninth_prefix_free floor strict ho f6 no
  let u := R.symm (coordinate (K:=K) i)
  have values (k : Fin 16) : u.val (pairIn k)=coordinate (K:=K) i k :=
    (read u k).symm.trans (congrFun (R.apply_symm_apply _) k)
  obtain ⟨a,d,identity⟩ := affine_feature_read w x affine u.property
  have e : u.val (pairIn i)=u.val (pairIn j) := by
    rw [identity _ ix,identity _ jx,equal]
  rw [values,values] at e
  simp [coordinate,ne.symm] at e

/-- The literal final positions are forced by the affine feature data.
The four-site case contains both, and the three-site case has the
penultimate in the affine feature and terminal in the separate
algebra feature. The latter terminal is an exact earlier copy. -/
theorem actual_affine_deficits_late_placement
    (floor : OrdinaryElevenNoWidthSixteen K)
    (strict : ∀ i j, i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (no : ¬AlignedOrdinaryTwelveWidthEighteen K)
    (nonaligned : firstSeed A b≠0)
    (stable : (annih (treeSpace A 9)).map (diag (nodes A))≤annih (treeSpace A 9))
    (w : Fin 18 → K)
    (affine : ∀ x : QuarticFeature A, QuarticLocalNine A x=
      affineColumns (profileRestrict (treeSpace A 4) x w))
    (support : InvariantQuarticAffineSupport A b w) :
    ∃ x : QuarticFeature A, ThreeFeaturePhases A w x ∧ QuarticLabel A penultimate18=x ∧
      ((Fintype.card (QuarticSites A x)=4 ∧ QuarticLabel A (Fin.last 17)=x ∧
        ∀ z≠x, QuarticLocalNine A z=⊤) ∨
       (Fintype.card (QuarticSites A x)=3 ∧ ∃ y≠x, QuarticLabel A (Fin.last 17)=y ∧
        profileDeficit (treeSpace A 4) (treeSpace A 9) y=1 ∧
        (∀ z≠x, z≠y → QuarticLocalNine A z=⊤) ∧
        ∃ i : Fin 16, ProfileEq (treeSpace A 9) (Fin.last 17) (pairIn i))) := by
  let F := treeSpace A 4
  let E := treeSpace A 9
  let t : Fin 18 := Fin.last 17
  let p : Fin 18 := penultimate18
  obtain ⟨_,rt,r,rIn,rp⟩ := actual_width_eighteen_nonalignable_terminal_contacts strict ho no
  obtain ⟨R,read⟩ := actual_width_eighteen_ninth_prefix_free floor strict ho f6 no
  have mask (j : Fin 18) (u : Fin 18 → K) (hu : u∈E) : profileIndicator F j*u∈E :=
    profileIndicator_mul_mem (actual_nonaligned_ninth_quartic_multipliers strict ho f6 nonaligned stable) j hu
  have must_late {x : QuarticFeature A} (ph : ThreeFeaturePhases A w x) :
      QuarticLabel A p=x ∨ QuarticLabel A t=x := by
    by_contra! neither
    have early (i : QuarticSites A x) : i.val.val<16 := by
      have np : i.val≠p := fun h=>neither.1 (h ▸ i.property)
      have nt : i.val≠t := fun h=>neither.2 (h ▸ i.property)
      have ne16 : i.val.val≠16 := fun h=>np (Fin.ext h)
      have ne17 : i.val.val≠17 := fun h=>nt (Fin.ext h)
      have lim := i.val.isLt
      omega
    obtain ⟨i,j,k,ij,ik,jk⟩ := ph
    let i' : Fin 16 := ⟨i.val.val,early i⟩
    let j' : Fin 16 := ⟨j.val.val,early j⟩
    let k' : Fin 16 := ⟨k.val.val,early k⟩
    have ij' : i'≠j' := early_fin_ne_of_physical_ne _ _ (fun h=>ij (congrArg w h))
    have ik' : i'≠k' := early_fin_ne_of_physical_ne _ _ (fun h=>ik (congrArg w h))
    let u := R.symm (coordinate (K:=K) i')
    have atI : u.val i.val=1 := by
      have e := (read u i').symm.trans (congrFun (R.apply_symm_apply _) i')
      simpa [coordinate,show pairIn i'=i.val from Fin.ext rfl] using e
    have atJ : u.val j.val=0 := by
      have e := (read u j').symm.trans (congrFun (R.apply_symm_apply _) j')
      simpa [coordinate,ij'.symm,show pairIn j'=j.val from Fin.ext rfl] using e
    have atK : u.val k.val=0 := by
      have e := (read u k').symm.trans (congrFun (R.apply_symm_apply _) k')
      simpa [coordinate,ik'.symm,show pairIn k'=k.val from Fin.ext rfl] using e
    obtain ⟨a,d,eq⟩ := affine_feature_read w x (affine x) u.property
    have eJ := eq j.val j.property
    have eK := eq k.val k.property
    rw [atJ] at eJ
    rw [atK] at eK
    have m : d*(w j.val-w k.val)=0 := by linear_combination eK-eJ
    have dz := (mul_eq_zero.mp m).resolve_right (sub_ne_zero.mpr jk)
    have az : a=0 := by simpa [dz] using eJ.symm
    have eI := eq i.val i.property
    rw [atI,az,dz,zero_mul,add_zero] at eI
    exact one_ne_zero eI
  obtain ⟨x,ph,form⟩ := support
  rcases form with ⟨sz,full,all⟩|⟨sz,y,yx,dy,full,closed,all⟩
  · have tx : QuarticLabel A t=x := by by_contra bad; exact rt (all t bad)
    have px : QuarticLabel A p=x := by
      by_contra bad
      exact rp (ann_zero_at_full_feature mask (full _ bad) rIn)
    exact ⟨x,ph,px,Or.inl ⟨sz,tx,full⟩⟩
  · have ty : QuarticLabel A t=y := by by_contra bad; exact rt (all t bad)
    have px : QuarticLabel A p=x := (must_late ph).resolve_right (fun tx=>yx (ty.symm.trans tx))
    have unital : (1 : Fin 18 → K)∈E := by
      change Φ FiniteRootedTree.leaf A∈_
      exact Φ_mem_treeSpace _ _ (by decide)
    have localAlgebra : ∀ u∈QuarticLocalNine A (QuarticLabel A t),
        ∀ v∈QuarticLocalNine A (QuarticLabel A t), u*v∈QuarticLocalNine A (QuarticLabel A t) := by
      rwa [ty]
    have copyAt := local_algebra_profile_matches_sample (F:=F) (X:=E) (pairIn : Fin 16→Fin 18)
      unital (zero_on_physical_prefix_of_observed R read) t (mask t) localAlgebra
    exact ⟨x,ph,px,Or.inr ⟨sz,y,yx,ty,dy,full,copyAt⟩⟩

#print axioms actual_affine_early_phases_injective
#print axioms actual_affine_deficits_late_placement

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
