module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Passing nested spaces to an image does not increase their relative rank -/
namespace RKCert.RelativeImageRank

open Module

variable {K V W : Type*} [Field K]
variable [AddCommGroup V] [Module K V] [Module.Finite K V]
variable [AddCommGroup W] [Module K W]

/-- The linear image of a flag loses at least as many dimensions at
its upper end as at its lower end. Neither map nor space is required
to be a coordinate projection. -/
theorem image_rank_gap_le (L : V →ₗ[K] W)
    {U T : Submodule K V} (inc : U≤T) :
    finrank K (T.map L)+finrank K U≤finrank K T+finrank K (U.map L) := by
  let V' := T.map L
  let P : Submodule K T := U.comap T.subtype
  let Q : Submodule K V' := (U.map L).comap V'.subtype
  let f : T →ₗ[K] V' := (L.comp T.subtype).codRestrict V'
    (fun u=>Submodule.mem_map_of_mem u.property)
  have onto : Function.Surjective f := by
    rintro ⟨y,hy⟩
    rcases hy with ⟨x,hx,hxy⟩
    exact ⟨⟨x,hx⟩,Subtype.ext hxy⟩
  have compatible : P≤Q.comap f := by
    intro x hx
    exact Submodule.mem_map_of_mem hx
  let g := P.mapQ Q f compatible
  have gonto : Function.Surjective g := by
    intro y
    obtain ⟨z,hz⟩ := Submodule.mkQ_surjective Q y
    obtain ⟨x,hx⟩ := onto z
    refine ⟨P.mkQ x,?_⟩
    change Q.mkQ (f x)=y
    rw [hx,hz]
  have bounds := LinearMap.finrank_le_finrank_of_surjective gonto
  have Pmap : P.map T.subtype=U := by
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact hv
    · intro hx
      exact ⟨⟨x,inc hx⟩,hx,rfl⟩
  have Qmap : Q.map V'.subtype=U.map L := by
    ext y
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact hv
    · intro hy
      exact ⟨⟨y,Submodule.map_mono inc hy⟩,hy,rfl⟩
  have pRank : finrank K P=finrank K U := by
    rw [←Submodule.finrank_map_subtype_eq T P,Pmap]
  have qRank : finrank K Q=finrank K (U.map L) := by
    rw [←Submodule.finrank_map_subtype_eq V' Q,Qmap]
  have domain := Submodule.finrank_quotient_add_finrank P
  have codomain := Submodule.finrank_quotient_add_finrank Q
  rw [pRank] at domain
  rw [qRank] at codomain
  change finrank K (V' ⧸ Q)≤finrank K (T ⧸ P) at bounds
  change finrank K (V' ⧸ Q)+finrank K (U.map L)=finrank K (T.map L) at codomain
  omega

#print axioms image_rank_gap_le

end RKCert.RelativeImageRank
end
