module
public import SDIRKSevenSingularFixedActual
public import SDIRKSevenSingularSpectralActual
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

def singularModelScale (front : Bool) (z u v : K) : K :=
  120960*causalT z (causalPhaseCoeffs u front) (arithmeticCoeffs v)

def singularModelClocks (front : Bool) (z u v : K) : Fin 7→K :=
  let H := causalPhaseCoeffs u front
  let B := arithmeticCoeffs v
  let t := singularModelScale front z u v
  ![t*(1+u),t*(if front then 1+2*u else 3-u),
    z*(120960*causalL z H B),z*(120960*causalM z H B),
    t*(z-1-2*v),t*(z-1-v),t*(z-1)]

def singularModelPhi (front : Bool) (u : K) (i : Fin 7) : K :=
  if i=0 then u else if i=1 then (if front then (u+2)/2 else 2-u) else 0

def singularModelR (z v t : K) (X : Fin 7→K) (i : Fin 7) : K :=
  (X 6-X i)*(-arithmeticKappa v*clockCardinal (z*t) X 5)+
    (X i-X 5)*(-clockCardinal (z*t) X 6)

/-- Scaled equality of all seven true clock reads, including both
middle coordinates but no division by the paid scale. -/
theorem actual_singular_clock_bank (ho : HasOrder 7 A b)
    (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (front : Bool) (fg : FrontTapGuard γ A front) (rg : RearTapGuard γ A b true)
     :
    let z := γ⁻¹
    let u := frontFirstGap γ A
    let v := rearFirstGap γ A
    let t := singularModelScale front z u v
    singularModelClocks front z u v=fun i : Fin 7=>t*clock z A i.succ := by
  intro z u v t
  let H := causalPhaseCoeffs u front
  let B := arithmeticCoeffs v
  obtain ⟨b5,rt⟩ := rg
  have rear := (actual_rear_phase ho ha hd hγ b5).resolve_left (fun l=>rt l.tapZero)
  have ct := actual_scalar_cross_contacts ho ha hd hγ front true fg ⟨b5,rt⟩
  rw [A_causal_coeffs] at ct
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
    rw [rear.third] at c
    change z*(1-nodes A 5)=1+2*v at c
    rw [x]
    linear_combination -c
  have t1 : clock z A 6=z-1-v := by
    have c := rear_bank_clock₁ ho ha hd hγ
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


theorem actual_singular_weight_read (ho : HasOrder 7 A b)
    (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0) (b0 : b 0=0)
    (front : Bool) (fg : FrontTapGuard γ A front) (rg : RearTapGuard γ A b true) :
    let z := γ⁻¹
    let u := frontFirstGap γ A
    let v := rearFirstGap γ A
    let t := singularModelScale front z u v
    let X := singularModelClocks front z u v
    ∀ i : Fin 7, clockCardinal (z*t) X i=clockDen X i*b i.succ := by
  intro z u v t X i
  let w (i : Fin 7) := b i.succ
  have law := actual_singular_clock_bank ho ha hd hγ front fg rg
  have xx : X=fun i : Fin 7=>t*clock γ⁻¹ A i.succ := law
  have m (k : Fin 7) : clockMoment X w k.val=(z*t)^k.val/(k.val+1:K) := by
    rw [xx,suffix_clock_moment_read b t b0,clock_moments_eight ho _ (by omega : k.val≤6)]
    dsimp [z]
    ring
  exact (clockDen_mul_weight (z*t) X w m i).symm

#print axioms actual_singular_clock_bank
#print axioms actual_singular_weight_read
end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
