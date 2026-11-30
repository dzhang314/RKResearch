module
public import SDIRKSevenLiteralCrossCuts
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Exact scalar evaluation of the four true supported word contacts

The two polynomial lifts are left symbolic, so the kernel's evaluation is
shared by Z/Z, Z/A, A/Z, and A/A. No individual spectral receipt enters. -/
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch FiniteRootedTree SDIRKSix
open scoped Matrix BigOperators

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

/-- Coefficients of p(1−2X+X²/2)+q(X−1)(X−(1+s)). -/
def causalCoeffs (s p q : K) : Fin 3 → K :=
  ![p+q*(1+s),-2*p-(2+s)*q,p/2+q]

def causalPhaseCoeffs (s : K) (arith : Bool) : Fin 3 → K :=
  causalCoeffs s (liftCoefficients s arith).1 (liftCoefficients s arith).2

/-- Coefficients of (J−I)H, where J is the ordinary primitive at zero. -/
def causalAdvance (h : Fin 3 → K) : Fin 4 → K :=
  ![-h 0,h 0-h 1,h 1/2-h 2,h 2/3]

/-- Uniform normalized moments of (X/z)^k F(X)G(z−X), expressed without
any division by z. The factorial formula fixes the exact arithmetic interface. -/
def betaCross {m n : ℕ} (z : K) (f : Fin m → K) (g : Fin n → K) (k : ℕ) : K :=
  ∑ i : Fin m, ∑ j : Fin n,
    f i*g j*(z^(i.val+j.val)*((Nat.factorial (i.val+k):ℕ):K)*
      ((Nat.factorial j.val:ℕ):K)/((Nat.factorial (i.val+j.val+k+1):ℕ):K))

def crossingValue (z a c : K) (h k : Fin 3 → K) (mf mr : Bool) : K :=
  match mf,mr with
  | false,false => betaCross z (causalAdvance h) (causalAdvance k) 0
  | true,false => z*betaCross z h (causalAdvance k) 1-a*betaCross z h (causalAdvance k) 0
  | false,true => z*betaCross z (causalAdvance h) k 1-c*betaCross z (causalAdvance h) k 0
  | true,true => z^2*betaCross z h k 2-(a+c)*z*betaCross z h k 1+a*c*betaCross z h k 0

lemma Z_causal_coeffs (s : K) : causalPhaseCoeffs s false=(![1,-2,1/2]:Fin 3→K) := by
  funext i
  fin_cases i <;> norm_num [causalPhaseCoeffs,liftCoefficients,causalCoeffs]

lemma A_causal_coeffs (s : K) : causalPhaseCoeffs s true=arithmeticCoeffs s := by
  funext i
  fin_cases i <;> norm_num [causalPhaseCoeffs,liftCoefficients,causalCoeffs,arithmeticCoeffs,
    arithmeticD] <;> ring

set_option maxHeartbeats 11000000 in
set_option maxRecDepth 4096 in
/-- Exact scalar word evaluation for all four causal combinations, before
substituting the tap coefficients. This is a fixed symbolic identity. -/
theorem crossing_word_beta (z u v a c pf qf pr qr : K) (mf mr : Bool) :
    Op.expectation (crossingWord z a c (borderLift false z u pf qf)
      (borderLift true z v pr qr) mf mr) =
        crossingValue z a c (causalCoeffs u pf qf) (causalCoeffs v pr qr) mf mr := by
  cases mf <;> cases mr
  all_goals
    norm_num [crossingWord,crossingAdvance,borderLift,borderQuadratic,Op.expectation,
      Op.foldTree,Op.J2,Op.N,Op.X,Op.Y,factorial,order,forestFactorial,
      PNat.mul_coe,PNat.add_coe,PNat.one_coe,crossingValue,causalCoeffs,causalAdvance,
      betaCross,Fin.sum_univ_succ,Fin.sum_univ_zero,Nat.factorial]
    ring

/-- Exact reflected primitive transfer for arbitrary two quadratic
coefficient vectors. The pairing is the beta form, not a physical
reversal or a supposition that the tableau has a reverse order. -/
theorem beta_primitive_transfer (z : K) (h k : Fin 3 → K) :
    betaCross z (causalAdvance h) k 0=betaCross z h (causalAdvance k) 0 := by
  norm_num [betaCross,causalAdvance,Fin.sum_univ_succ,Fin.sum_univ_zero,Nat.factorial]
  ring

def causalT (z : K) (h k : Fin 3 → K) : K := betaCross z h (causalAdvance k) 0

def causalL (z : K) (h k : Fin 3 → K) : K := betaCross z h (causalAdvance k) 1

def causalM (z : K) (h k : Fin 3 → K) : K := betaCross z (causalAdvance h) k 1

def causalQ (z : K) (h k : Fin 3 → K) : K := betaCross z (causalAdvance h) (causalAdvance k) 0

def causalP (z : K) (h k : Fin 3 → K) : K :=
  betaCross z h k 2*(causalT z h k)^2-
    (causalL z h k+causalM z h k)*betaCross z h k 1*causalT z h k+
    causalL z h k*causalM z h k*betaCross z h k 0

structure ScalarCrossContacts (z a c : K) (h k : Fin 3 → K) : Prop where
  nn : causalQ z h k=0
  xn : z*causalL z h k=a*causalT z h k
  nx : z*causalM z h k=c*causalT z h k
  xx : z^2*betaCross z h k 2-(a+c)*z*betaCross z h k 1+a*c*betaCross z h k 0=0

omit [CharZero K] in
theorem pivot_free_center_contact {z a c T L M S₀ S₁ S₂ : K} (hz : z≠0)
    (l : z*L=a*T) (m : z*M=c*T) (g : z^2*S₂-(a+c)*z*S₁+a*c*S₀=0) :
    S₂*T^2-(L+M)*S₁*T+L*M*S₀=0 := by
  have e : z^2*(S₂*T^2-(L+M)*S₁*T+L*M*S₀)=0 := by
    calc
      _ = z^2*S₂*T^2-(z*L+z*M)*z*S₁*T+(z*L)*(z*M)*S₀ := by ring
      _ = (z^2*S₂-(a+c)*z*S₁+a*c*S₀)*T^2 := by rw [l,m]; ring
      _ = _ := by rw [g,zero_mul]
  exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero 2 hz)

omit [CharZero K] in
theorem ScalarCrossContacts.pivot_free {z a c : K} {h k : Fin 3 → K}
    (hC : ScalarCrossContacts z a c h k) (hz : z≠0) : causalP z h k=0 :=
  pivot_free_center_contact hz hC.xn hC.nx hC.xx

variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8 → K} {γ : K}

/-- All four scalar beta contacts now hold for the true original clocks and
phase words. No center pivot, reverse HasOrder, or all-active hypothesis. -/
theorem actual_scalar_cross_contacts (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) (af ar : Bool)
    (hf : FrontTapGuard γ A af) (hr : RearTapGuard γ A b ar) :
    ScalarCrossContacts γ⁻¹ (clock γ⁻¹ A 3) (clock γ⁻¹ A 4)
      (causalPhaseCoeffs (frontFirstGap γ A) af) (causalPhaseCoeffs (rearFirstGap γ A) ar) := by
  let z := γ⁻¹
  let a := clock z A 3
  let c := clock z A 4
  let h := causalPhaseCoeffs (frontFirstGap γ A) af
  let k := causalPhaseCoeffs (rearFirstGap γ A) ar
  have e (mf mr : Bool) : crossingValue z a c h k mf mr=0 := by
    have v := actual_crossing_expectations ho ha hd hγ af ar hf hr mf mr
    unfold phaseLift at v
    rw [crossing_word_beta] at v
    exact v
  refine ⟨e false false,sub_eq_zero.mp (e true false),?_,e true true⟩
  have r := e false true
  change z*causalM z h k-c*betaCross z (causalAdvance h) k 0=0 at r
  rw [beta_primitive_transfer] at r
  exact sub_eq_zero.mp r

/-- The exact normalized un-deflated Q/P passed to the arithmetic
certificate. Every zero center parameter is retained. -/
theorem actual_causal_QP (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) (af ar : Bool)
    (hf : FrontTapGuard γ A af) (hr : RearTapGuard γ A b ar) :
    let z := γ⁻¹
    let h := causalPhaseCoeffs (frontFirstGap γ A) af
    let k := causalPhaseCoeffs (rearFirstGap γ A) ar
    causalQ z h k=0 ∧ causalP z h k=0 := by
  have c := actual_scalar_cross_contacts ho ha hd hγ af ar hf hr
  exact ⟨c.nn,c.pivot_free (inv_ne_zero hγ)⟩

#print axioms crossing_word_beta
#print axioms actual_scalar_cross_contacts
#print axioms actual_causal_QP

end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
