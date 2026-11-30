module
public import SDIRKSevenSingularUnitSound
public import SDIRKSevenSingularUnitData
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch RKResearch.Certified.Graded RKResearch.Certified.Graded.SDIRKSeven.FractionFreeSquare
open RKResearch.Certified.MixedResidue.AAFour
open scoped Matrix BigOperators

noncomputable section
variable {K : Type} [Field K] [CharZero K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}
local instance : RKResearch.Certified.MixedResidue.Arithmetic K := ringArith K

structure SingularGhostAllReplays : Prop where
  simple : SimpleGhostReplays
  fixedStride : FixedStrideReplays
  frontZ : SingularSpectralReplays false
  frontA : SingularSpectralReplays true
  unitZ : singularUnitPassed false singularUnitsZ=true
  unitA : singularUnitPassed true singularUnitsA=true

/-- A singular front κ=0 cannot occur with an invisible seed and a
zero first weight. No other physical weights, leaders, or clock
separations are assumed. The residue checks earn the actual rear
κ, middle scale and all seven nonzero weights before the paid square. -/
theorem no_actual_singular_ghost_of_replays (e : SingularGhostAllReplays)
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) (invisible : weightedSeed A b=0)
    (b0 : b 0=0) (ku : arithmeticKappa (frontFirstGap γ A)=0) : False := by
  have core (front : Bool) (p : SingularSpectralReplays front)
      (d : SingularUnitCertificate) (dcheck : singularUnitPassed front d=true)
      (fg : FrontTapGuard γ A front) : False := by
    let z := γ⁻¹
    let u := frontFirstGap γ A
    let v := rearFirstGap γ A
    let t := singularModelScale front z u v
    let X := singularModelClocks front z u v
    let W := clockCardinal (z*t) X
    let phi := singularModelPhi front u
    let R := singularModelR z v t X
    obtain ⟨rg,f,lin⟩ := actual_singular_degree30_and_gap_of_replays e.simple e.fixedStride front p ho ha hd hγ b0 ku fg
    have data_eq : singularDegree30Data front=(singularProjData front).degree30 := by cases front <;> rfl
    have gap_eq : singularGapRawData front=singularGapData front := by cases front <;> rfl
    obtain ⟨guards,contr⟩ := singularUnit_actual_nonzeros front d dcheck (z:=z) (u:=u) (v:=v) ku
      (by simpa only [data_eq] using f) (by simpa only [gap_eq] using lin)
    rw [singularGuardTape_read] at guards
    change t*arithmeticKappa v*(∏ i : Fin 7,(420:K)*W i)≠0 at guards
    have ht : t≠0 := fun h=>guards (by rw [h,zero_mul,zero_mul])
    have hv : arithmeticKappa v≠0 := fun h=>guards (by rw [h,mul_zero,zero_mul])
    have nW (i : Fin 7) : W i≠0 := by
      intro n
      have q : (∏ j : Fin 7,(420:K)*W j)=0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by rw [n,mul_zero])
      exact guards (by rw [q,mul_zero])
    have br (i : Fin 7) : W i=clockDen X i*b i.succ := actual_singular_weight_read ho ha hd hγ b0 front fg rg i
    have bn (i : Fin 7) : b i.succ≠0 := fun n=>nW i (by rw [br,n,mul_zero])
    have xx : X=fun i : Fin 7=>t*clock γ⁻¹ A i.succ := actual_singular_clock_bank ho ha hd hγ front fg rg
    have sq := actual_suffix_singular_square ho ha hd hγ invisible b0 bn hv ht
    let ph (i : Fin 7) := singularFrontAdvance γ A i.succ
    let Xa (i : Fin 7) := t*clock γ⁻¹ A i.succ
    simp only [show t*γ⁻¹=z*t from mul_comm t z] at sq
    change squareGate Xa (clockDen Xa) (clockCardinal (z*t) Xa) ph (singularModelR z v t Xa) 0 1=0 at sq
    have Xeq : Xa=X := xx.symm
    rw [Xeq] at sq
    have frontRead := actual_singular_front_advance ho ha hd hγ ku
    have ph0 : ph 0=phi 0 := frontRead.second
    have ph1 : ph 1=phi 1 := by
      cases front
      · have zf : FrontZeroPhase γ A := (actual_front_phase ho ha hd hγ).resolve_right
          (fun q=>q.tapLive (by
            change A 2 1=0 at fg
            unfold frontNearTap
            rw [fg,zero_div]))
        exact frontRead.thirdZ zf
      · have af : FrontArithmeticPhase γ A := (actual_front_phase ho ha hd hγ).resolve_left
          (fun q=>fg q.tapZero)
        exact frontRead.thirdA af
    have e0 : squareGate X (clockDen X) W phi R 0 1=0 := by
      change squareGate X (clockDen X) W ph R 0 1=0 at sq
      unfold squareGate headNumerator at sq ⊢
      rwa [ph0,ph1] at sq
    apply contr
    rw [singularGateTape_read]
    change (4*420^12:K)*squareGate X (clockDen X) W phi R 0 1=0
    rw [e0,mul_zero]
  by_cases t : A 2 1=0
  · exact core false e.frontZ singularUnitsZ e.unitZ t
  · exact core true e.frontA singularUnitsA e.unitA (div_ne_zero t hγ)

#print axioms no_actual_singular_ghost_of_replays
end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
