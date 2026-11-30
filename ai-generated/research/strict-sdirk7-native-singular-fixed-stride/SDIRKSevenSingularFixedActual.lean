module
public import SDIRKSevenSingularFixedSound
public import SDIRKSevenSingularFixedData
public import SDIRKSevenSimpleGhostActual
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch RKResearch.Certified.Graded
open RKResearch.Certified.Graded.SDIRKSeven.FractionFreeSquare
open RKResearch.Certified.MixedResidue.AAFour
open scoped Matrix BigOperators

noncomputable section
variable {K : Type} [Field K] [CharZero K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}

structure FixedStrideReplays : Prop where
  z1 : fixedSingularPass false false fixedSingularZ1=true
  z2 : fixedSingularPass false true fixedSingularZ2=true
  a1 : fixedSingularPass true false fixedSingularA1=true
  a2 : fixedSingularPass true true fixedSingularA2=true

/-- Scaled equality of all seven true clock reads, including both
middle coordinates but no division by the paid scale. -/
theorem actual_fixed_stride_clock_bank (ho : HasOrder 7 A b)
    (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (front two : Bool) (fg : FrontTapGuard γ A front) (rg : RearTapGuard γ A b true)
    (rv : rearFirstGap γ A=fixedStrideVal two) :
    let z := γ⁻¹
    let u := frontFirstGap γ A
    let t := fixedModelScale front two z u
    fixedModelClocks front two z u=fun i : Fin 7=>t*clock z A i.succ := by
  intro z u t
  let v : K := fixedStrideVal two
  let H := causalPhaseCoeffs u front
  let B := arithmeticCoeffs v
  obtain ⟨b5,rt⟩ := rg
  have rear := (actual_rear_phase ho ha hd hγ b5).resolve_left (fun l=>rt l.tapZero)
  have ct := actual_scalar_cross_contacts ho ha hd hγ front true fg ⟨b5,rt⟩
  have jv : rearFirstGap γ A=v := rv
  rw [jv,A_causal_coeffs] at ct
  have f1 : clock z A 1=1+u := front_bank_clock₁ ha hd hγ
  have f2 : clock z A 2=if front then 1+2*u else 3-u := by
    have c2 := front_bank_clock₂ (A:=A) hγ
    cases front
    · change A 2 1=0 at fg
      have q := (actual_front_phase ho ha hd hγ).resolve_right (fun l=>l.tapLive (by
        unfold frontNearTap
        rw [fg,zero_div]))
      rw [q.third] at c2
      change clock z A 2=3-u
      linear_combination c2
    · change frontNearTap γ A≠0 at fg
      have q := (actual_front_phase ho ha hd hγ).resolve_left (fun l=>fg l.tapZero)
      rw [q.third] at c2
      exact c2
  have x (i : Fin 8) : clock z A i=z*nodes A i :=
    congrFun (clock_scale z A) i
  have t0 : clock z A 5=z-1-2*v := by
    have c := rear_bank_clock₂ ho ha hd hγ
    rw [rear.third,jv] at c
    change z*(1-nodes A 5)=1+2*v at c
    rw [x]
    linear_combination -c
  have t1 : clock z A 6=z-1-v := by
    have c := rear_bank_clock₁ ho ha hd hγ
    rw [jv] at c
    change z*(1-nodes A 6)=1+v at c
    rw [x]
    linear_combination -c
  have t2 : clock z A 7=z-1 := by
    have c := rear_bank_clock₀ ho ha hd hγ
    change z*(1-nodes A 7)=1 at c
    rw [x]
    linear_combination -c
  funext i
  fin_cases i
  · change t*(1+u)=t*clock z A 1; rw [f1]
  · change t*(if front then 1+2*u else 3-u)=t*clock z A 2; rw [f2]
  · change z*(120960*causalL z H B)=t*clock z A 3
    have g := ct.xn
    change z*causalL z H B=clock z A 3*causalT z H B at g
    change z*(120960*causalL z H B)=120960*causalT z H B*clock z A 3
    linear_combination (120960:K)*g
  · change z*(120960*causalM z H B)=t*clock z A 4
    have g := ct.nx
    change z*causalM z H B=clock z A 4*causalT z H B at g
    change z*(120960*causalM z H B)=120960*causalT z H B*clock z A 4
    linear_combination (120960:K)*g
  · change t*(z-1-2*v)=t*clock z A 5; rw [t0]
  · change t*(z-1-v)=t*clock z A 6; rw [t1]
  · change t*(z-1)=t*clock z A 7; rw [t2]

theorem actual_fixed_stride_cardinal_zero (ho : HasOrder 7 A b)
    (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0) (b0 : b 0=0)
    (front two : Bool) (fg : FrontTapGuard γ A front) (rg : RearTapGuard γ A b true)
    (rv : rearFirstGap γ A=fixedStrideVal two) :
    let z := γ⁻¹
    let u := frontFirstGap γ A
    let t := fixedModelScale front two z u
    let X := fixedModelClocks front two z u
    X 3=X (fixedModelPeer two) → clockCardinal (z*t) X 3=0 := by
  intro z u t X rep
  let w (i : Fin 7) := b i.succ
  have law := actual_fixed_stride_clock_bank ho ha hd hγ front two fg rg rv
  have xx : X=fun i : Fin 7=>t*clock γ⁻¹ A i.succ := law
  have m (k : Fin 7) : clockMoment X w k.val=(z*t)^k.val/(k.val+1:K) := by
    rw [xx,suffix_clock_moment_read b t b0,clock_moments_eight ho _ (by omega : k.val≤6)]
    dsimp [z]
    ring
  have n : fixedModelPeer two∈Finset.univ.erase (3:Fin 7) := by cases two <;> decide
  have zero : clockDen X 3=0 := by
    unfold clockDen
    exact Finset.prod_eq_zero n (sub_eq_zero.mpr rep)
  have r := clockDen_mul_weight (z*t) X w m 3
  rw [zero,zero_mul] at r
  exact r.symm

/-- Standard-only exclusion of both literal special strides, separately
from the large singular-front A spectral fibers. -/
theorem no_actual_singular_rear_fixed_stride_of_replays (e : FixedStrideReplays)
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (b0 : b 0=0) (ku : arithmeticKappa (frontFirstGap γ A)=0)
    (rg : RearTapGuard γ A b true)
    (stride : rearFirstGap γ A=1 ∨ rearFirstGap γ A=2) : False := by
  have main {front two : Bool} {p : FixedSingularCertificate} (fg : FrontTapGuard γ A front)
      (rv : rearFirstGap γ A=fixedStrideVal two)
      (check : fixedSingularPass front two p=true)
      (nq : p.contactScale≠0) (nr : p.repeatScale≠0) (nm : p.meanScale≠0) : False := by
    have p := actual_scalar_cross_contacts ho ha hd hγ front true fg rg
    rw [rv,A_causal_coeffs] at p
    exact no_fixed_singular_contact check nq nr nm ku (inv_ne_zero hγ)
      p.nn (p.pivot_free (inv_ne_zero hγ)) (actual_fixed_stride_cardinal_zero ho ha hd hγ b0 front two fg rg rv)
  by_cases f : A 2 1=0
  · rcases stride with low|high
    · exact main (front:=false) (two:=false) f low e.z1 (by decide) (by decide) (by decide)
    · exact main (front:=false) (two:=true) f high e.z2 (by decide) (by decide) (by decide)
  · have h : FrontTapGuard γ A true := div_ne_zero f hγ
    rcases stride with low|high
    · exact main (front:=true) (two:=false) h low e.a1 (by decide) (by decide) (by decide)
    · exact main (front:=true) (two:=true) h high e.a2 (by decide) (by decide) (by decide)

/-- With the separately proved rear Z/G exclusions, these literal gaps
are impossible for any singular-front chart with zero first weight. -/
theorem actual_singular_rear_nonexceptional_of_replays (e : FixedStrideReplays)
    (s : SimpleGhostReplays)
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (b0 : b 0=0) (ku : arithmeticKappa (frontFirstGap γ A)=0) :
    rearFirstGap γ A≠1 ∧ rearFirstGap γ A≠2 := by
  obtain ⟨b5,ra⟩ := actual_kappa_zero_rear_live_arithmetic_of_replays s ho ha hd hγ ku
  have no := no_actual_singular_rear_fixed_stride_of_replays e ho ha hd hγ b0 ku ⟨b5,ra.tapLive⟩
  exact ⟨fun h=>no (Or.inl h),fun h=>no (Or.inr h)⟩

#print axioms actual_singular_rear_nonexceptional_of_replays

#print axioms actual_fixed_stride_clock_bank
#print axioms actual_fixed_stride_cardinal_zero
#print axioms no_actual_singular_rear_fixed_stride_of_replays
end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
