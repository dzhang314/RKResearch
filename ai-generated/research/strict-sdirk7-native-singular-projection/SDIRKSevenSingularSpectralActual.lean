module
public import SDIRKSevenSingularSpectralSound
public import SDIRKSevenSingularSpectralZData
public import SDIRKSevenSingularSpectralAData
import Mathlib.Tactic.FinCases

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

def singularProjData (front : Bool) : SingularProjectionCertificate :=
  if front then singularProjA else singularProjZ

def singularGapData (front : Bool) : SingularGapCertificate :=
  if front then singularGapA else singularGapZ

structure SingularSpectralReplays (front : Bool) : Prop where
  projection : singularProjectionPassed front (singularProjData front)=true
  deflation : singularGapScalePassed front (singularGapData front)=true
  tail : singularLinearTailCheck front=true
  quartic2 : singularQuarticPassed (singularProjData front).stride2
    (singularGapData front) ((singularGapData front).reads 0) 2=true
  quartic1 : singularQuarticPassed (singularProjData front).stride1
    (singularGapData front) ((singularGapData front).reads 1) 1=true
  quartic0 : singularQuarticPassed (singularProjData front).stride0
    (singularGapData front) ((singularGapData front).reads 2) 0=true

theorem singular_proj_norm_nonzero (front : Bool) : (singularProjData front).norm≠0 := by
  cases front <;> decide

theorem singular_quartic_norms_nonzero (front : Bool) (i : Fin 3) :
    ((singularGapData front).reads i).readScale≠0 ∧ ((singularGapData front).reads i).unitNorm≠0 := by
  cases front <;> fin_cases i <;> decide

end RKResearch.Certified.MixedResidue.AAFour

namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch RKResearch.Certified.Graded RKResearch.Certified.MixedResidue.AAFour
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] [CharZero K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}

theorem actual_singular_degree30_and_gap_of_replays (ze : SimpleGhostReplays) (fe : FixedStrideReplays)
    (front : Bool) (sp : SingularSpectralReplays front)
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (b0 : b 0=0) (ku : arithmeticKappa (frontFirstGap γ A)=0)
    (fa : FrontTapGuard γ A front) :
    let z := γ⁻¹
    let u := frontFirstGap γ A
    let v := rearFirstGap γ A
    RearTapGuard γ A b true ∧
      singularZRead u z ku (singularProjData front).degree30=0 ∧
      (singularZRead u z ku (singularGapData front).const+
        v*singularZRead u z ku (singularGapData front).lead=0) := by
  intro z u v
  obtain ⟨b5,rr⟩ := actual_kappa_zero_rear_live_arithmetic_of_replays ze ho ha hd hγ ku
  let rear : RearTapGuard γ A b true := ⟨b5,rr.tapLive⟩
  obtain ⟨r1,r2⟩ := actual_singular_rear_nonexceptional_of_replays fe ze ho ha hd hγ b0 ku
  obtain ⟨_,_,_,d,_⟩ := terminal_chronology ho ha hd hγ
  have v0 : v≠0 := div_ne_zero (sub_ne_zero.mpr d) hγ
  have p := actual_causal_QP ho ha hd hγ front true fa rear
  rw [A_causal_coeffs] at p
  refine ⟨rear,?_ ,?_⟩
  · exact singular_degree30_zero sp.projection (singular_proj_norm_nonzero front)
      sp.deflation sp.tail sp.quartic2 sp.quartic1 sp.quartic0
      (singular_quartic_norms_nonzero front) ku (inv_ne_zero hγ) r2 r1 v0 p.1 p.2
  · exact singular_reduced_gap_zero sp.deflation sp.tail ku (inv_ne_zero hγ) p.1 p.2

#print axioms actual_singular_degree30_and_gap_of_replays

end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
