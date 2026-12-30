module
public import RKCert.OperatorFiltration
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section
namespace RKCert.LinearFiltration

open Module
noncomputable section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Rank after ignoring the invariant directions in B.
Using a supremum in the ambient space avoids constructing quotient
operators and is exactly the rank of the image in V/B. -/
def effectiveRank (U B : Submodule K V) : ℕ :=
  finrank K (U ⊔ B : Submodule K V) - finrank K B

theorem effectiveRank_eq_zero_iff (U B : Submodule K V) :
    effectiveRank U B=0 ↔ U≤B := by
  rw [effectiveRank,Nat.sub_eq_zero_iff_le]
  constructor
  · intro h
    have he := Submodule.eq_of_le_of_finrank_le (le_sup_right : B≤U⊔B) h
    rw [he]
    exact le_sup_left
  · intro h
    rw [sup_eq_right.mpr h]

theorem effectiveRank_eq_finrank_sub (U B : Submodule K V) :
    effectiveRank U B=finrank K U-finrank K (U⊓B : Submodule K V) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq U B
  unfold effectiveRank
  omega

/-- The same measured rank is the ordinary rank of the image under
any linear map having kernel B. This includes the quotient projection
and coordinate restriction maps. -/
theorem effectiveRank_eq_finrank_map {V₂ : Type*} [AddCommGroup V₂] [Module K V₂]
    (U : Submodule K V) (f : V→ₗ[K] V₂) :
    effectiveRank U f.ker=finrank K (U.map f) := by
  have h := (f.domRestrict U).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,←Submodule.finrank_map_subtype_eq U (f.domRestrict U).ker,
    LinearMap.ker_domRestrict,Submodule.map_comap_subtype] at h
  rw [effectiveRank_eq_finrank_sub]
  omega

/-- Invariant words modulo an invariant subspace. Their ambient
supremum with B grows until it contains the full hull. -/
theorem operatorHull_sup_invariant (G : Set (Module.End K V)) (U B : Submodule K V)
    (hB : ∀ E∈G,B≤B.comap E) :
    operatorHull G (U⊔B)=operatorHull G U⊔B := by
  apply le_antisymm
  · apply operatorHull_le_of_invariant G
    · exact sup_le_sup_right (le_operatorHull G U) B
    · intro E he
      apply sup_le
      · intro v hv
        exact (le_sup_left : operatorHull G U≤operatorHull G U⊔B) (operatorHull_invariant G U he hv)
      · intro v hv
        exact (le_sup_right : B≤_⊔B) (hB E he hv)
  · apply sup_le
    · apply operatorHull_le_of_invariant G
      · exact le_sup_left.trans (le_operatorHull G (U⊔B))
      · exact fun E he=>operatorHull_invariant G _ he
    · exact le_sup_right.trans (le_operatorHull G _)

theorem effectiveRank_word_growth (G : Set (Module.End K V)) (U B : Submodule K V)
    (hB : ∀ E∈G,B≤B.comap E) (n : ℕ) :
    min (effectiveRank (operatorHull G U) B) (effectiveRank U B+n)≤
      effectiveRank (wordSpace G U n) B := by
  let F : ℕ→Submodule K V := fun n=>wordSpace G U n⊔B
  have hF : Monotone F := fun a b h=>sup_le_sup_right (wordSpace_mono G U h) B
  have hstep : ∀ n E, E∈G → F n≤(F (n+1)).comap E := by
    intro n E he
    apply sup_le
    · intro v hv
      exact (le_sup_left : wordSpace G U (n+1)≤wordSpace G U (n+1)⊔B) (wordSpace_step G U n E he hv)
    · intro v hv
      exact (le_sup_right : B≤_⊔B) (hB E he hv)
  have h := rank_growth G F hF hstep 0 n
  change min (finrank K (operatorHull G (wordSpace G U 0⊔B)))
    (finrank K (wordSpace G U 0⊔B : Submodule K V)+n)≤finrank K (wordSpace G U (0+n)⊔B : Submodule K V) at h
  rw [wordSpace_zero,operatorHull_sup_invariant G U B hB,zero_add] at h
  have hu := Submodule.finrank_mono (le_sup_right : B≤U⊔B)
  have hh := Submodule.finrank_mono (le_sup_right : B≤operatorHull G U⊔B)
  have hn := Submodule.finrank_mono (le_sup_right : B≤wordSpace G U n⊔B)
  unfold effectiveRank
  omega

/-- The two slot dimensions of a restricted pairing coincide after
removing their radicals. -/
theorem effectiveRank_pairing_symm (H : Submodule K V) (J : Submodule K (Dual K V)) :
    effectiveRank H J.dualCoannihilator=effectiveRank J H.dualAnnihilator := by
  have hs := Submodule.finrank_sup_add_finrank_inf_eq H J.dualCoannihilator
  have ha := Subspace.finrank_add_finrank_dualAnnihilator_eq H
  have hb := Subspace.finrank_add_finrank_dualCoannihilator_eq (J⊔H.dualAnnihilator)
  rw [Submodule.dualCoannihilator_sup_eq,Subspace.dualAnnihilator_dualCoannihilator_eq,inf_comm] at hb
  have h1 := Submodule.finrank_mono (le_sup_right : J.dualCoannihilator≤H⊔J.dualCoannihilator)
  have h2 := Submodule.finrank_mono (le_sup_right : H.dualAnnihilator≤J⊔H.dualAnnihilator)
  unfold effectiveRank
  omega

/-- Orthogonal subspaces of the two slots together cannot exceed the
rank of the original restricted pairing. No nondegeneracy assumption
on the ambient pairing or on either seed is required. -/
theorem effectiveRank_orthogonal_add_le (H : Submodule K V) (J : Submodule K (Dual K V))
    {X : Submodule K V} {Y : Submodule K (Dual K V)}
    (hX : X≤H) (hY : Y≤J) (hXY : X≤Y.dualCoannihilator) :
    effectiveRank X J.dualCoannihilator+effectiveRank Y H.dualAnnihilator≤
      effectiveRank H J.dualCoannihilator := by
  have hB : J.dualCoannihilator≤Y.dualCoannihilator := by
    intro v hv
    apply (Submodule.mem_dualCoannihilator _).mpr
    intro f hf
    exact (Submodule.mem_dualCoannihilator _).mp hv f (hY hf)
  have hinf : (H⊓Y.dualCoannihilator)⊓J.dualCoannihilator=H⊓J.dualCoannihilator := by
    rw [inf_assoc,inf_eq_right.mpr hB]
  have hdim := Submodule.finrank_mono
    (sup_le_sup_right (le_inf hX hXY) J.dualCoannihilator)
  have hs := Submodule.finrank_sup_add_finrank_inf_eq H J.dualCoannihilator
  have ht := Submodule.finrank_sup_add_finrank_inf_eq (H⊓Y.dualCoannihilator) J.dualCoannihilator
  rw [hinf] at ht
  have ha := Subspace.finrank_add_finrank_dualAnnihilator_eq H
  have hb := Subspace.finrank_add_finrank_dualCoannihilator_eq (Y⊔H.dualAnnihilator)
  rw [Submodule.dualCoannihilator_sup_eq,Subspace.dualAnnihilator_dualCoannihilator_eq,inf_comm] at hb
  have h1 := Submodule.finrank_mono (le_sup_right : J.dualCoannihilator≤X⊔J.dualCoannihilator)
  have h2 := Submodule.finrank_mono (le_sup_right : H.dualAnnihilator≤Y⊔H.dualAnnihilator)
  have h3 := Submodule.finrank_mono (le_sup_right : J.dualCoannihilator≤H⊔J.dualCoannihilator)
  unfold effectiveRank
  omega

/-- The observation rank of two invariant hulls must pay for both
observable seed ranks and all paid word steps, when their restricted
pairing is nonzero. -/
theorem effectiveRank_paired_words (G : Set (Module.End K V))
    (U : Submodule K V) (W : Submodule K (Dual K V)) (n m : ℕ)
    (horth : wordSpace G U n≤
      (wordSpace ((fun E : Module.End K V=>E.dualMap) '' G) W m).dualCoannihilator)
    (hne : ¬ operatorHull G U≤
      (operatorHull ((fun E : Module.End K V=>E.dualMap) '' G) W).dualCoannihilator) :
    effectiveRank U (operatorHull ((fun E : Module.End K V=>E.dualMap) '' G) W).dualCoannihilator+
      effectiveRank W (operatorHull G U).dualAnnihilator+n+m≤
      effectiveRank (operatorHull G U)
        (operatorHull ((fun E : Module.End K V=>E.dualMap) '' G) W).dualCoannihilator := by
  let D := (fun E : Module.End K V=>E.dualMap) '' G
  let H := operatorHull G U
  let J := operatorHull D W
  change ¬ H≤J.dualCoannihilator at hne
  have hB : ∀ E∈G,J.dualCoannihilator≤J.dualCoannihilator.comap E := by
    intro E he v hv
    apply (Submodule.mem_dualCoannihilator _).mpr
    intro f hf
    exact (Submodule.mem_dualCoannihilator _).mp hv _ (operatorHull_invariant D W ⟨E,he,rfl⟩ hf)
  have hC : ∀ E∈D,H.dualAnnihilator≤H.dualAnnihilator.comap E := by
    rintro _ ⟨E,he,rfl⟩ f hf
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro v hv
    exact (Submodule.mem_dualAnnihilator _).mp hf _ (operatorHull_invariant G U he hv)
  have hu : effectiveRank U J.dualCoannihilator>0 := by
    by_contra! hz
    apply hne
    apply operatorHull_le_of_invariant G _ hB
    exact (effectiveRank_eq_zero_iff U _).mp (by omega)
  have hw : effectiveRank W H.dualAnnihilator>0 := by
    by_contra! hz
    have hj : J≤H.dualAnnihilator := operatorHull_le_of_invariant D
      ((effectiveRank_eq_zero_iff W _).mp (by omega)) hC
    apply hne
    intro v hv
    apply (Submodule.mem_dualCoannihilator _).mpr
    intro f hf
    exact (Submodule.mem_dualAnnihilator _).mp (hj hf) _ hv
  have h1 := effectiveRank_word_growth G U J.dualCoannihilator hB n
  have h2 := effectiveRank_word_growth D W H.dualAnnihilator hC m
  have hs := effectiveRank_pairing_symm H J
  have h3 := effectiveRank_orthogonal_add_le H J (wordSpace_le_hull G U n)
    (wordSpace_le_hull D W m) horth
  change effectiveRank U J.dualCoannihilator+effectiveRank W H.dualAnnihilator+n+m≤effectiveRank H J.dualCoannihilator
  have hpos : 0<effectiveRank H J.dualCoannihilator := by
    by_contra! hz
    exact hne ((effectiveRank_eq_zero_iff H _).mp (by omega))
  change min (effectiveRank H J.dualCoannihilator) _≤_ at h1
  change min (effectiveRank J H.dualAnnihilator) _≤_ at h2
  rw [←hs] at h2
  omega

end
end RKCert.LinearFiltration
