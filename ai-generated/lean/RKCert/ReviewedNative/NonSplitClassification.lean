module
public import RKCert.ReviewedNative.FilteredStump
public import RKCert.ReviewedNative.SplitCoordinateAlgebra
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Nilpotent.Basic

@[expose] public section
namespace RKResearch.Certified.FilteredStump
open RKResearch FiniteRootedTree TreeStumpMinimal FilteredShift PrescribedTreeStump
open scoped FiniteRootedTree Matrix Classical
noncomputable section
variable {K B : Type*} [Field K] [CommRing B] [Algebra K B]

/-- Every finite-dimensional commutative algebra either splits into
ground-field coordinates or has a square-free polynomial obstruction. -/
theorem split_or_squareFree [FiniteDimensional K B] [Nontrivial B] :
    (∃ d : ℕ, Nonempty (B ≃ₐ[K] (Fin d → K))) ∨
    (∃ v : B, ∀ as : List K, as.Nodup →
      ((as.map (fun a=>v-algebraMap K B a)).prod)≠0) := by
  classical
  by_cases hr : IsReduced B
  · letI := hr
    letI : IsArtinianRing B := IsArtinianRing.of_finite K B
    letI (I : MaximalSpectrum B) : Field (B ⧸ I.asIdeal) := Ideal.Quotient.field _
    by_cases h : ∀ I : MaximalSpectrum B,
        Function.Surjective (algebraMap K (B ⧸ I.asIdeal))
    · let e (I : MaximalSpectrum B) : (B ⧸ I.asIdeal) ≃ₐ[K] K :=
        (AlgEquiv.ofBijective (Algebra.ofId K (B ⧸ I.asIdeal))
          ⟨(algebraMap K (B ⧸ I.asIdeal)).injective,h I⟩).symm
      let E := ((IsArtinianRing.equivPi B).restrictScalars K).trans (AlgEquiv.piCongrRight e)
      letI := Fintype.ofFinite (MaximalSpectrum B)
      let f := Fintype.equivFin (MaximalSpectrum B)
      left
      refine ⟨Fintype.card (MaximalSpectrum B),⟨E.trans ?_⟩⟩
      exact AlgEquiv.piCongrLeft' K (fun _ : MaximalSpectrum B=>K) f
    · right
      push_neg at h
      obtain ⟨I,hI⟩:=h
      change ¬ (∀ y, ∃ a, algebraMap K (B ⧸ I.asIdeal) a = y) at hI
      push_neg at hI
      obtain ⟨y,hy⟩:=hI
      obtain ⟨v,hv⟩:=Ideal.Quotient.mk_surjective (I:=I.asIdeal) y
      refine ⟨v,fun as _=>fieldFactor_rootProduct_ne (Ideal.Quotient.mkₐ K I.asIdeal) v ?_ as⟩
      intro a
      change Ideal.Quotient.mk I.asIdeal v ≠ _
      rw [hv]
      exact (hy a).symm
  · right
    have h : ¬∀ v:B, v^2=0 → v=0 := by
      intro hh
      exact hr ((isReduced_iff_pow_one_lt 2 (by decide)).mpr hh)
    push_neg at h
    obtain ⟨v,hv,hn⟩:=h
    exact ⟨v,fun as ha=>squareZero_rootProduct_ne v hn (by simpa [pow_two] using hv) as ha⟩

/-- Splitting is equivalent to individual split square-free annihilation.
The list of coordinate values supplies the converse direction. -/
theorem split_iff_squareFree_annihilation [FiniteDimensional K B] [Nontrivial B] :
    (∃ d : ℕ, Nonempty (B ≃ₐ[K] (Fin d → K))) ↔
    (∀ v : B, ∃ as : List K, as.Nodup ∧
      ((as.map (fun a=>v-algebraMap K B a)).prod)=0) := by
  classical
  constructor
  · rintro ⟨d,⟨E⟩⟩ v
    let as := (Finset.univ.image (E v)).toList
    refine ⟨as,Finset.nodup_toList _,?_⟩
    apply E.injective
    rw [map_zero]
    funext i
    let f : B→ₐ[K] K := (Pi.evalAlgHom K (fun _ : Fin d=>K) i).comp E.toAlgHom
    change f ((as.map (fun a=>v-algebraMap K B a)).prod)=0
    have h : E v i∈as := Finset.mem_toList.mpr (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    have hv : ∀ l : List K, E v i∈l →
        f ((l.map (fun a=>v-algebraMap K B a)).prod)=0 := by
      intro l hl
      induction l with
      | nil => simp at hl
      | cons a l ih =>
        simp only [List.map_cons,List.prod_cons,map_mul,map_sub,AlgHom.commutes]
        rcases List.mem_cons.mp hl with he | hm
        · change (E v i-algebraMap K K a)*_ = 0
          rw [he,Algebra.algebraMap_self_apply,sub_self,zero_mul]
        · rw [ih hm,mul_zero]
    exact hv as h
  · intro h
    rcases split_or_squareFree (K:=K) (B:=B) with hs | ⟨v,hv⟩
    · exact hs
    · obtain ⟨as,ha,hz⟩ := h v
      exact (hv as ha hz).elim

/-- Every nonsplit, reachable and observable finite algebra requires
linearly growing width from arbitrary RK tableaux realizing its prefixes. -/
theorem nonsplit_uniform_stage_bound [FiniteDimensional K B]
    [Nontrivial B]
    (D : B→ₗ[K] B) (out : B→ₗ[K] K)
    (hreach : Submodule.span K (Set.range (algebraWeight D))=⊤)
    (hobs : ∀ v:B,v≠0 → ∃ C : Stump,algebraRead D out C v≠0)
    (hn : ¬ ∃ d : ℕ, Nonempty (B ≃ₐ[K] (Fin d → K))) :
    ∃ G H : ℕ, ∀ (s p : ℕ) (A : Matrix (Fin s) (Fin s) K) (b : Fin s→K),
      (∀ t,t.order.val≤p → out (algebraWeight D t)=b ⬝ᵥΦ t A) →
      p<G*s+H+1 := by
  obtain ⟨v,hv⟩ := (split_or_squareFree (K:=K) (B:=B)).resolve_left hn
  exact exists_uniform_stage_bound D out v (by rw [hreach]; exact Submodule.mem_top) hobs hv

/-- Over a finite field a nonsplit finite model has a finite cutoff,
regardless of how many stages are allowed. -/
theorem nonsplit_uniform_finite_field_bound [Fintype K] [FiniteDimensional K B]
    [Nontrivial B]
    (D : B→ₗ[K] B) (out : B→ₗ[K] K)
    (hreach : Submodule.span K (Set.range (algebraWeight D))=⊤)
    (hobs : ∀ v:B,v≠0 → ∃ C : Stump,algebraRead D out C v≠0)
    (hn : ¬ ∃ d : ℕ, Nonempty (B ≃ₐ[K] (Fin d → K))) :
    ∃ N : ℕ, ∀ (s p : ℕ) (A : Matrix (Fin s) (Fin s) K) (b : Fin s→K),
      (∀ t,t.order.val≤p → out (algebraWeight D t)=b ⬝ᵥΦ t A) → p<N := by
  obtain ⟨v,hv⟩ := (split_or_squareFree (K:=K) (B:=B)).resolve_left hn
  exact exists_uniform_finite_field_bound D out v (by rw [hreach]; exact Submodule.mem_top) hobs hv

end
end RKResearch.Certified.FilteredStump
