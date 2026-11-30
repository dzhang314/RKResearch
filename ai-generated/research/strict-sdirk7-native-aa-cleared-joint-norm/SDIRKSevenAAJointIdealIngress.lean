module
public import SDIRKSevenAAClearedPencil
public import SDIRKSevenAAGenericSpectralIngress
public import SDIRKSevenAALeaderActual
public import FiniteFreeResidueLift

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open RKResearch Module
open RKResearch.Certified.CoefficientResultant
open RKResearch.Certified.Graded.SDIRKSeven.Border
open RKResearch.FiniteFreeResidueLift
open scoped BigOperators Matrix

noncomputable section

section Integral
variable {R S : Type*} [CommRing R] [CommRing S]

local instance {T : Type*} [CommRing T] : Arithmetic T := ringArith T

/-- The actual joint geometric selectors. The bare cubic is the same
fourfold Hermite polynomial used by the checked projection. -/
def aaJointSelectors (z s w : R) (i : Fin 4) : R :=
  if i=0 then aaProjectionH z s
  else if i=1 then evalCoeffs (fun j=>coeffBiv z s (qCoeffs j)) w
  else if i=2 then evalCoeffs (fun j=>coeffBiv z s (bareCoeffs j)) w
  else aaSecondaryD z s w

private theorem aaBiv_map' (f : R→+*S) (z s : R) (p : BivCoeff) :
    f (coeffBiv z s p)=coeffBiv (f z) (f s) p := by
  simp only [coeffBivMap_apply]
  change f (TowerVector.ure (TowerVector.ure (fun c:Int=>(c:R)) z) s p)=
    TowerVector.ure (TowerVector.ure (fun c:Int=>(c:S)) (f z)) (f s) p
  simp_rw [ure_map_hom,map_intCast]

theorem aaJointSelectors_map (f : R→+*S) (z s w : R) (i : Fin 4) :
    f (aaJointSelectors z s w i)=aaJointSelectors (f z) (f s) (f w) i := by
  unfold aaJointSelectors
  split_ifs
  · exact ProgramMap.bihorner_map (ringProgram f) z s secondaryHCoeffs
  · simp only [evalCoeffs,map_sum,map_mul,map_pow,aaBiv_map']
  · simp only [evalCoeffs,map_sum,map_mul,map_pow,aaBiv_map']
  · exact trihorner_map (ringProgram f) z s w secondaryDCoeffs

end Integral

variable {K : Type*} [Field K] [CharZero K]

theorem aaJointSelectors_zero {z u v : K} (p : AAAlgebraicPoint z u v)
    (h : aaProjectionH z (u+v)=0) (d : aaSecondaryD z (u+v) (u*v)=0) :
    ∀ i,aaJointSelectors z (u+v) (u*v) i=0 := by
  intro i
  unfold aaJointSelectors
  split_ifs
  · exact h
  · simp_rw [primaryQ_read]
    rw [aa_symQ_exact,p.Q]
  · simp_rw [primaryBare_read]
    rw [aa_symBare_exact,p.reduced,mul_zero]
  · exact d

section FiniteModel
variable {R T A B I : Type*} [CommRing R] [CommRing T] [Nontrivial T]
  [CommRing A] [CommRing B] [Algebra R A] [Algebra T B] [Fintype I] [DecidableEq I]

/-- The exact, reusable whole-fiber endpoint. All residue generators are
literal polynomial selectors or three-row minors of the integral physical
pencil. The finite Boolean-to-unit-ideal step is intentionally separate. -/
theorem no_AA_of_joint_unit_ideal
    (ρ : R→+*T) (red : A→+*B) (base : R→+*K) (e : A→+*K)
    (b : Basis I R A) (c : Basis I T B) (surj : Function.Surjective ρ)
    (comp : Compatible ρ red b c) (scalar : ∀ r,e (algebraMap R A r)=base r)
    (inj : Function.Injective base) (z s w u v : A) (σ : K)
    (p : AAAlgebraicPoint (e z) (e u) (e v))
    (su : e s=e u+e v) (wu : e w=e u*e v)
    (h : aaProjectionH (e z) (e s)=0) (d : aaSecondaryD (e z) (e s) (e w)=0)
    (rows : ∀ i,aaQuadraticValue (aaMinorCoeffs (e z) (e u) (e v) i) σ=0)
    (units : Ideal.span (Set.range fun i => red (pencilGenerators (aaJointSelectors z s w)
      (aaPolyMinorCoeffs z u v) i))=⊤) : False := by
  apply no_pencil_of_residue_span_top ρ red base e b c surj comp scalar inj (aaJointSelectors z s w)
    (aaPolyMinorCoeffs z u v) units
  refine ⟨σ,?_,?_⟩
  · intro i
    rw [aaJointSelectors_map,su,wu]
    rw [su] at h
    rw [su,wu] at d
    exact aaJointSelectors_zero p h d i
  · intro i
    simp only [aaPolyMinorCoeffs_map]
    have v := aaPolyRows_vanish p rows i
    simp only [aaQuadraticValue] at v
    simpa only [mul_comm σ,mul_comm (σ^2)] using v

/-- This is literal original-order ingress, with a single final algebra
certificate over a compatible finite free algebra. There is no reverse
ordinary order or arithmetic clock hypothesis in addition to the A/A
near-tap, read and spacing guards already used for the actual pencil. -/
theorem actual_guarded_AA_no_order_of_joint_unit_ideal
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
    (inj : Function.Injective base) (z s w u v : A)
    (zr : e z=γ⁻¹) (ur : e u=frontFirstGap γ A₀) (vr : e v=rearFirstGap γ A₀)
    (su : e s=e u+e v) (wu : e w=e u*e v)
    (units : Ideal.span (Set.range fun i => red (pencilGenerators (aaJointSelectors z s w)
      (aaPolyMinorCoeffs z u v) i))=⊤) : False := by
  obtain ⟨point,pencil⟩ := actual_AA_coefficient_rows ho ha hd hγ vis hb hf hr f1 f2 r6 r5 u1 u2 v1 v2
  have pp : AAAlgebraicPoint (e z) (e u) (e v) := by rwa [zr,ur,vr]
  have hh := (aa_actual_H_or_leader_zero_of_literal_receipts dReceipt hReceipt pp).resolve_left
    (aa_leader_ne_of_literal_replays primary leader pp)
  have dd := actual_AA_secondaryD_zero_of_literal_coefficients dReceipt pp
  apply no_AA_of_joint_unit_ideal ρ red base e b c surj comp scalar inj z s w u v (endScale γ⁻¹ A₀) pp su wu
  · rw [su]
    exact hh
  · rw [su,wu]
    exact dd
  · rwa [zr,ur,vr]
  · exact units

end FiniteModel

#print axioms aaJointSelectors_map
#print axioms aaJointSelectors_zero
#print axioms no_AA_of_joint_unit_ideal
#print axioms actual_guarded_AA_no_order_of_joint_unit_ideal

end
end RKResearch.Certified.MixedResidue.AAFour
end
