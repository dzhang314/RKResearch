module
public import SDIRKSevenAAChosenPencilNorm
public import SDIRKSevenAAJointIdealIngress

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open RKResearch Module
open RKResearch.Certified.Graded.SDIRKSeven.Border
open RKResearch.FiniteFreeResidueLift
open scoped Matrix

noncomputable section

/-- The single W-remainder used on the whole cubic, fourfold Bare plus
the norm of the chosen physical pencil determinant. -/
def aaCubicNormUnit {R : Type*} [CommRing R] (z s w : R) : R :=
  aaJointSelectors z s w 2+aaChosenPencilNorm z s w

theorem aaCubicNormUnit_map {R T : Type*} [CommRing R] [CommRing T] (f : R→+*T) (z s w : R) :
    f (aaCubicNormUnit z s w)=aaCubicNormUnit (f z) (f s) (f w) := by
  simp only [aaCubicNormUnit,map_add,aaJointSelectors_map,aaChosenPencilNorm_map]

/-- When the F and Q root equations have already been encoded in the
finite model, only H and the single cubic unit remain as generators. -/
def aaCubicNormGenerators {R : Type*} [CommRing R] (z s w : R) (i : Fin 2) : R :=
  if i=0 then aaProjectionH z s else aaCubicNormUnit z s w

theorem aaCubicNormGenerators_map {R T : Type*} [CommRing R] [CommRing T]
    (f : R→+*T) (z s w : R) (i : Fin 2) :
    f (aaCubicNormGenerators z s w i)=aaCubicNormGenerators (f z) (f s) (f w) i := by
  unfold aaCubicNormGenerators
  split_ifs
  · exact aaJointSelectors_map f z s w 0
  · exact aaCubicNormUnit_map f z s w

/-- Auditable local-to-joint arithmetic interface: prove a residue
unit only after quotienting by H. No irreducibility of either the clock
quadratic or the retained W cubic is a premise. -/
theorem aaTwoGenerator_span_top_of_quotient_unit {R T : Type*} [CommRing R] [CommRing T]
    (red : R→+*T) (surj : Function.Surjective red) (h k : R)
    (ker : ∀ a,red a=0 → a∈Ideal.span ({h}:Set R))
    (u : IsUnit (red k)) :
    Ideal.span (Set.range fun i : Fin 2=>if i=0 then h else k)=⊤ := by
  let J : Ideal R := Ideal.span (Set.range fun i : Fin 2=>if i=0 then h else k)
  have hm : h∈J := Ideal.subset_span ⟨0,rfl⟩
  have km : k∈J := Ideal.subset_span ⟨1,rfl⟩
  obtain ⟨fin,g⟩ := isUnit_iff_exists_inv.mp u
  obtain ⟨a,ar⟩ := surj fin
  have e : red (1-k*a)=0 := by rw [map_sub,map_one,map_mul,ar,g,sub_self]
  have hold : Ideal.span ({h}:Set R)≤J := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hm)
  have z := hold (ker (1-k*a) e)
  have wk : k*a∈J := by rw [mul_comm]; exact Ideal.mul_mem_left J a km
  have both := J.add_mem z wk
  rw [sub_add_cancel] at both
  exact (Ideal.eq_top_iff_one J).mpr both

variable {K : Type*} [Field K] [CharZero K]

theorem aaCubicNormUnit_zero {z u v σ : K} (p : AAAlgebraicPoint z u v)
    (hhh : aaProjectionH z (u+v)=0) (ddd : aaSecondaryD z (u+v) (u*v)=0)
    (rows : ∀ i,aaQuadraticValue (aaMinorCoeffs z u v i) σ=0) :
    aaCubicNormUnit z (u+v) (u*v)=0 := by
  rw [aaCubicNormUnit,aaJointSelectors_zero p hhh ddd 2,aaChosenPencilNorm_of_rows p rows,add_zero]

section FiniteModel
variable {R T A B I : Type*} [CommRing R] [CommRing T] [Nontrivial T]
  [CommRing A] [CommRing B] [Algebra R A] [Algebra T B] [Fintype I] [DecidableEq I]

/-- Original HasOrder exclusion conditional on the simplified two-generator
unit ideal in the residue model. F and Q are used in the model, not added
as additional physical assumptions. The proof is standard-axiom only. -/
theorem actual_guarded_AA_no_order_of_cubic_norm_unit
    (primary : primaryCoeffPassed=true) (dReceipt : secondaryCoeffPassed=true)
    (hReceipt : secondaryHPassed=true) (leader : leaderAllPassed=true)
    {A₀ : Matrix (Fin 8) (Fin 8) K} {b₀ : Fin 8→K} {γ : K}
    (ho : HasOrder 7 A₀ b₀) (ha : A₀.IsLowerTriangular) (hd : ∀ i,A₀ i i=γ) (hγ : γ≠0)
    (vis : weightedSeed A₀ b₀≠0) (hb : ∀ i,b₀ i≠0)
    (hf : frontNearTap γ A₀≠0) (hr : rearNearTap γ A₀ b₀≠0)
    (f1 : seed γ⁻¹ A₀ 1≠0) (f2 : seed γ⁻¹ A₀ 2≠0) (r6 : seed γ⁻¹ A₀ 6≠0) (r5 : seed γ⁻¹ A₀ 5≠0)
    (u1 : frontFirstGap γ A₀≠1) (u2 : frontFirstGap γ A₀≠2)
    (v1 : rearFirstGap γ A₀≠1) (v2 : rearFirstGap γ A₀≠2)
    (ρ : R→+*T) (red : A→+*B) (base : R→+*K) (e : A→+*K)
    (b : Basis I R A) (c : Basis I T B) (surj : Function.Surjective ρ)
    (comp : Compatible ρ red b c) (scalar : ∀ r,e (algebraMap R A r)=base r)
    (inj : Function.Injective base) (z s w : A)
    (zr : e z=γ⁻¹) (sr : e s=frontFirstGap γ A₀+rearFirstGap γ A₀)
    (wr : e w=frontFirstGap γ A₀*rearFirstGap γ A₀)
    (units : Ideal.span (Set.range fun i => red (aaCubicNormGenerators z s w i))=⊤) : False := by
  let u := frontFirstGap γ A₀
  let v := rearFirstGap γ A₀
  obtain ⟨point,rows⟩ := actual_AA_coefficient_rows ho ha hd hγ vis hb hf hr f1 f2 r6 r5 u1 u2 v1 v2
  have p : AAAlgebraicPoint γ⁻¹ u v := point
  have h := (aa_actual_H_or_leader_zero_of_literal_receipts dReceipt hReceipt p).resolve_left
    (aa_leader_ne_of_literal_replays primary leader p)
  have d := actual_AA_secondaryD_zero_of_literal_coefficients dReceipt p
  have nk := aaCubicNormUnit_zero p h d rows
  apply not_common_zero_of_residue_span_top_injective ρ red base e b c surj comp scalar inj
    (aaCubicNormGenerators z s w) units
  intro i
  rw [aaCubicNormGenerators_map,zr,sr,wr]
  unfold aaCubicNormGenerators
  split_ifs
  · exact h
  · exact nk

end FiniteModel

#print axioms aaCubicNormUnit_map
#print axioms aaTwoGenerator_span_top_of_quotient_unit
#print axioms aaCubicNormUnit_zero
#print axioms actual_guarded_AA_no_order_of_cubic_norm_unit

end
end RKResearch.Certified.MixedResidue.AAFour
end
