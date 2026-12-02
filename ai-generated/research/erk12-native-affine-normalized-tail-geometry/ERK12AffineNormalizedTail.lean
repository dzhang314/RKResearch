module

public import ERK12AffineEarlierRepresentatives

@[expose] public section

/-! # Normalized physical affine readback in the rank-three chart -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse
open scoped Classical

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- Normalize the physically earlier same-feature anchors to 0 and 1.
The literal penultimate parameter is neither 0 nor 1. The terminal
parameter is unrestricted when it lies in this feature: it may
coincide with an earlier or later parameter. The conclusions concern
all actual grade-nine columns. -/
theorem actual_invariant_affine_normalized_tail
    (floor : OrdinaryElevenNoWidthSixteen K)
    (strict : ∀ i j, i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (no : ¬AlignedOrdinaryTwelveWidthEighteen K)
    (nonaligned : firstSeed A b≠0)
    (stable : (annih (treeSpace A 9)).map (diag (nodes A))≤annih (treeSpace A 9))
    {clockEig : K} (eigen : diag (nodes A) (firstSeed A b)=clockEig • firstSeed A b)
    {w : Fin 18 → K} (hw : w∈treeSpace A 5) (x : QuarticFeature A)
    (affine : QuarticLocalNine A x=affineColumns (profileRestrict (treeSpace A 4) x w))
    (three : ThreeFeaturePhases A w x) (px : QuarticLabel A penultimate18=x)
    (size : (QuarticLabel A (Fin.last 17)=x → Fintype.card (QuarticSites A x)=4) ∧
      (QuarticLabel A (Fin.last 17)≠x → Fintype.card (QuarticSites A x)=3)) :
    ∃ a d : Fin 16, a<d ∧
      QuarticLabel A (pairIn a)=x ∧ QuarticLabel A (pairIn d)=x ∧
      ∃ θ τ : K, θ≠0 ∧ θ≠1 ∧
        (∀ v∈treeSpace A 9,
          v penultimate18=v (pairIn a)+θ*(v (pairIn d)-v (pairIn a)) ∧
          (QuarticLabel A (Fin.last 17)=x →
            v (Fin.last 17)=v (pairIn a)+τ*(v (pairIn d)-v (pairIn a)))) := by
  classical
  let t := Fin.last 17
  let p := penultimate18
  obtain ⟨a,d,ad,ax,dx,positions⟩ := affine_feature_two_earlier_sites px size
  let u := w (pairIn a)
  let v := w (pairIn d)
  have uv : u≠v := actual_affine_early_phases_injective floor strict ho f6 no w x affine ad.ne ax dx
  let Δ := v-u
  have dn : Δ≠0 := sub_ne_zero.mpr uv.symm
  obtain ⟨_,rt,_⟩ := actual_width_eighteen_nonalignable_terminal_contacts strict ho no
  have pDistinct : ¬(w p=u ∨ w p=v) := by
    intro pShared
    have tShared (tx : QuarticLabel A t=x) : w t=u ∨ w t=v := by
      by_contra! different
      let F := treeSpace A 4
      let R := profileRestrict F (profileSiteOf F t)
      let r := firstSeed A b
      let j : ProfileFibre F (profileSiteOf F t) := ⟨t,rfl⟩
      have one : R (1 : Fin 18 → K)=1 := rfl
      have oneIn : (1 : Fin 18 → K)∈treeSpace A 9 := by
        change Φ FiniteRootedTree.leaf A∈_
        exact Φ_mem_treeSpace _ _ (by decide)
      have wm : w∈treeSpace A 9 := treeSpace_mono A (by decide : 5≤9) hw
      have pay {s q : Fin 18 → K} (hs : s∈treeSpace A 9) (hq : q∈treeSpace A 9) :
          row (R r) ((R s)*(R q))=0 :=
        actual_invariant_eigen_feature_pairing_zero strict ho f6 nonaligned stable eigen t hs hq
      have m0 : row (R r) 1=0 := by simpa only [one,one_mul] using pay oneIn oneIn
      have m1 : row (R r) (R w)=0 := by simpa only [one,one_mul] using pay oneIn wm
      have m2 : row (R r) ((R w)*(R w))=0 := pay wm wm
      have rest (k : ProfileFibre F (profileSiteOf F t)) (other : k≠j) :
          R w k=u ∨ R w k=v := by
        have kx : QuarticLabel A k.val=x := k.property.trans tx
        change w k.val=u ∨ w k.val=v
        rcases positions k.val kx with ha|hd|hp|ht
        · exact Or.inl (congrArg w ha)
        · exact Or.inr (congrArg w hd)
        · exact hp.symm ▸ pShared
        · exact (other (Subtype.ext ht)).elim
      have gone := row_zero_at_of_quadratic_moments m0 m1 m2 j u v different.1 different.2 rest
      exact rt (show r t=0 from gone)
    have cover (i : QuarticSites A x) : w i.val=u ∨ w i.val=v := by
      rcases positions i.val i.property with ha|hd|hp|ht
      · exact Or.inl (congrArg w ha)
      · exact Or.inr (congrArg w hd)
      · exact hp.symm ▸ pShared
      · have tx := i.property
        rw [ht] at tx
        exact ht.symm ▸ tShared tx
    obtain ⟨i,j,k,ij,ik,jk⟩ := three
    rcases cover i with h|h <;> rcases cover j with e|e <;> rcases cover k with f|f <;> simp_all
  let θ := (w p-u)/Δ
  let τ := (w t-u)/Δ
  have p0 : θ≠0 := div_ne_zero (sub_ne_zero.mpr (fun h=>pDistinct (Or.inl h))) dn
  have p1 : θ≠1 := by
    intro equal
    have z : θ*Δ=w p-u := div_mul_cancel₀ _ dn
    rw [equal,one_mul] at z
    apply pDistinct
    right
    change v-u=w p-u at z
    have equality : v=w p := by linear_combination z
    exact equality.symm
  refine ⟨a,d,ad,ax,dx,θ,τ,p0,p1,?_⟩
  intro g hg
  let R := profileRestrict (treeSpace A 4) x
  have inR : R g∈QuarticLocalNine A x := Submodule.mem_map_of_mem hg
  rw [affine] at inR
  obtain ⟨c,k,eq⟩ := mem_affineColumns_iff.mp inR
  have read (i : Fin 18) (ix : QuarticLabel A i=x) : g i=c+k*w i := by
    let q : QuarticSites A x := ⟨i,ix⟩
    exact eq q
  have proto (i : Fin 18) (ix : QuarticLabel A i=x) :
      g i=g (pairIn a)+((w i-u)/Δ)*(g (pairIn d)-g (pairIn a)) := by
    have z : ((w i-u)/Δ)*Δ=w i-u := div_mul_cancel₀ _ dn
    rw [read _ ix,read _ ax,read _ dx]
    change c+k*w i=c+k*u+((w i-u)/Δ)*(c+k*v-(c+k*u))
    linear_combination -k*z
  exact ⟨proto p px,fun tx=>proto t tx⟩

#print axioms actual_invariant_affine_normalized_tail

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
