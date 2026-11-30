module
public import SDIRKSevenAnchoredLiteralMoments
public import SDIRKSevenExactCrossContacts
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Actual fixed-center contacts as paid anchored polynomial moments -/
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch Polynomial
open scoped Matrix BigOperators

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

def polyAt {n : ℕ} (f : Fin n → K) (Y : K[X]) : K[X] :=
  ∑ i : Fin n, C (f i) * Y^i.val

def anchorPolynomial : K[X] := X^2-C 4*X+C 2

def shiftedAnchor (a : K) : K[X] := (X-C a)*anchorPolynomial

def rearHPolynomial (z v : K) : K[X] := polyAt (arithmeticCoeffs v) (C z-X)

def rearGPolynomial (z v : K) : K[X] :=
  polyAt (causalAdvance (arithmeticCoeffs v)) (C z-X)

def pushedAnchor (z a : K) : K[X] →ₗ[K] K :=
  (uniformMean z).comp (LinearMap.mulLeft K (shiftedAnchor a))

omit [CharZero K] in
theorem pushedAnchor_apply (z a : K) (P : K[X]) :
    pushedAnchor z a P=uniformMean z (shiftedAnchor a*P) := rfl

private theorem anchor_eq_twice_Z :
    anchorPolynomial = C (2:K)*polyAt zeroCausalCoeffs X := by
  norm_num [anchorPolynomial,polyAt,zeroCausalCoeffs,Fin.sum_univ_succ,Fin.sum_univ_zero]
  have sq : C (2:K)^2 = C (4:K) := by rw [←map_pow]; norm_num
  have prod : C (2:K)*C (1/2:K)=(1:K[X]) := by rw [←map_mul]; norm_num
  ring_nf
  rw [sq,mul_assoc (X^2),prod,mul_one]

private theorem uniform_binomial (z : K) (i j : ℕ) :
    uniformMean z ((X:K[X])^i*(C z-X)^j) =
      z^(i+j)*∑ k ∈ Finset.range (j+1), (-1:K)^k*((j.choose k:ℕ):K)/((i+k+1:ℕ):K) := by
  have e : ((X:K[X])^i*(C z-X)^j)=
      ∑ k ∈ Finset.range (j+1),
        C (z^(j-k)*(-1:K)^k*((j.choose k:ℕ):K))*X^(i+k) := by
    rw [sub_eq_neg_add,add_pow,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [show -(X:K[X])=C (-1:K)*X by simp,mul_pow,pow_add,map_mul,map_pow,
      Polynomial.C_eq_natCast]
    ring
  rw [e,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [C_mul',map_smul,smul_eq_mul,uniformMean_X_pow]
  have h : j-k+(i+k)=i+j := by have he := Finset.mem_range.mp hk; omega
  have zpow : z^(j-k)*z^(i+k)=z^(i+j) := by rw [←pow_add,h]
  calc
    _ = (z^(j-k)*z^(i+k))*((-1:K)^k*((j.choose k:ℕ):K)/((i+k+1:ℕ):K)) := by ring
    _ = _ := by rw [zpow]

set_option maxHeartbeats 1400000 in
private theorem uniform_betaBasis (z : K) (i j : ℕ) (hi : i≤4) (hj : j≤3) :
    uniformMean z ((X:K[X])^i*(C z-X)^j) =
      z^(i+j)*((i.factorial:ℕ):K)*((j.factorial:ℕ):K)/((i+j+1).factorial:K) := by
  rw [uniform_binomial]
  interval_cases i <;> interval_cases j <;>
    norm_num [Finset.sum_range_succ,Nat.factorial,Nat.choose] <;> ring

private theorem uniform_coeff_beta {m n : ℕ} (z : K) (f : Fin m → K) (g : Fin n → K)
    (r : ℕ) (hm : ∀ i : Fin m,i.val+r≤4) (hn : ∀ j : Fin n,j.val≤3) :
    uniformMean z ((X:K[X])^r*polyAt f X*polyAt g (C z-X)) =
      z^r * betaCross z f g r := by
  simp only [polyAt,Finset.mul_sum,Finset.sum_mul,map_sum,betaCross]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have e : (X:K[X])^r*(C (f i)*X^i.val)*(C (g j)*(C z-X)^j.val)=
      C (f i*g j)*(X^(i.val+r)*(C z-X)^j.val) := by
    rw [pow_add,map_mul]
    ring
  rw [e,C_mul',map_smul,smul_eq_mul,uniform_betaBasis z _ _ (hm i) (hn j)]
  have hPow : z^(i.val+r+j.val)=z^r*z^(i.val+j.val) := by
    rw [←pow_add]
    congr 1
    omega
  have e : (i.val+r+j.val+1)=(i.val+j.val+r+1) := by omega
  rw [hPow,e]
  ring

omit [CharZero K] in
private theorem shift_one_polynomial (a : K) (P Q : K[X]) :
    (X-C a)*(C (2:K)*P)*Q =
      C (2:K)*(((X:K[X])^1*P*Q)-C a*(X^0*P*Q)) := by ring

omit [CharZero K] in
private theorem shift_two_polynomial (a c : K) (P Q : K[X]) :
    (X-C c)*((X-C a)*(C (2:K)*P))*Q =
      C (2:K)*(((X:K[X])^2*P*Q)-C (a+c)*(X^1*P*Q)+C (a*c)*(X^0*P*Q)) := by
  simp only [map_add,map_mul]
  ring

/-- Genuine center contacts in the canonical zero/arithmetic orientation.
The scalar reflection below uses no reversed row order. -/
theorem ScalarCrossContacts.scalarMirror {z a c : K} {h k : Fin 3→K}
    (hC : ScalarCrossContacts z a c h k) :
    ScalarCrossContacts z (z-c) (z-a) k h := by
  have e := causal_reflection z h k
  refine ⟨e.Q.trans hC.nn,?_,?_,?_⟩
  · rw [e.L,e.T]
    linear_combination -hC.nx
  · rw [e.M,e.T]
    linear_combination -hC.xn
  · rw [e.S2,e.S1,e.S0]
    linear_combination hC.xx

omit [CharZero K] in
theorem anchored_center_reads {z v a c : K}
    (hC : ScalarCrossContacts z a c zeroCausalCoeffs (arithmeticCoeffs v))
    (hn : causalT z zeroCausalCoeffs (arithmeticCoeffs v)≠0) :
    a=z*causalL z zeroCausalCoeffs (arithmeticCoeffs v)/
         causalT z zeroCausalCoeffs (arithmeticCoeffs v) ∧
    c=z*causalM z zeroCausalCoeffs (arithmeticCoeffs v)/
         causalT z zeroCausalCoeffs (arithmeticCoeffs v) :=
  ⟨(eq_div_iff hn).mpr hC.xn.symm,(eq_div_iff hn).mpr hC.nx.symm⟩

/-- The two anchored four-site moments, paid by actual supported words.
The optional arithmetic normalization is handled as a pure scalar. -/
theorem anchored_paid_shifted_moments {z v a c : K}
    (hC : ScalarCrossContacts z a c zeroCausalCoeffs (arithmeticCoeffs v)) :
    pushedAnchor z a (rearGPolynomial z v)=0 ∧
    pushedAnchor z a ((X-C c)*rearHPolynomial z v)=0 := by
  have h₀ (i : Fin 3) : i.val+0≤4 := by have :=i.isLt; omega
  have h₁ (i : Fin 3) : i.val+1≤4 := by have :=i.isLt; omega
  have h₂ (i : Fin 3) : i.val+2≤4 := by have :=i.isLt; omega
  have g₃ (j : Fin 4) : j.val≤3 := by have :=j.isLt; omega
  have k₃ (j : Fin 3) : j.val≤3 := by have :=j.isLt; omega
  constructor
  · rw [pushedAnchor_apply,shiftedAnchor,anchor_eq_twice_Z,rearGPolynomial,
      shift_one_polynomial,C_mul',map_smul,map_sub,C_mul',map_smul,
      uniform_coeff_beta z _ _ 1 h₁ g₃,uniform_coeff_beta z _ _ 0 h₀ g₃]
    simp only [smul_eq_mul,pow_one,pow_zero,one_mul]
    change 2*(z*causalL z zeroCausalCoeffs (arithmeticCoeffs v)-
      a*causalT z zeroCausalCoeffs (arithmeticCoeffs v))=0
    rw [hC.xn,sub_self,mul_zero]
  · rw [pushedAnchor_apply,shiftedAnchor,anchor_eq_twice_Z,rearHPolynomial]
    have eq : (X-C a)*(C (2:K)*polyAt (n:=3) zeroCausalCoeffs X)*
        ((X-C c)*polyAt (arithmeticCoeffs v) (C z-X)) =
        (X-C c)*((X-C a)*(C (2:K)*polyAt (n:=3) zeroCausalCoeffs X))*
          polyAt (arithmeticCoeffs v) (C z-X) := by ring
    rw [eq,shift_two_polynomial,C_mul',map_smul,map_add,map_sub,C_mul',map_smul,
      C_mul',map_smul,uniform_coeff_beta z _ _ 2 h₂ k₃,
      uniform_coeff_beta z _ _ 1 h₁ k₃,uniform_coeff_beta z _ _ 0 h₀ k₃]
    simp only [smul_eq_mul,pow_one,pow_zero,one_mul]
    linear_combination 2*hC.xx

variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}

theorem actual_ZA_anchored_contacts
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ)
    (hγ : γ≠0) (f : A 2 1=0) (vis : weightedSeed A b≠0) (r : rearNearTap γ A b≠0) :
    ScalarCrossContacts γ⁻¹ (clock γ⁻¹ A 3) (clock γ⁻¹ A 4)
      zeroCausalCoeffs (arithmeticCoeffs (rearFirstGap γ A)) := by
  have g7 := (terminal_seed_formula ho ha hd hγ).1 vis
  have b5 := actual_rear_weight_live_of_seed ho ha hd hγ g7
  have h := actual_scalar_cross_contacts ho ha hd hγ false true f ⟨b5,r⟩
  rwa [Z_causal_coeffs,A_causal_coeffs] at h

theorem actual_AZ_anchored_contacts
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ)
    (hγ : γ≠0) (f : frontNearTap γ A≠0) (r : A 6 5=0) :
    ScalarCrossContacts γ⁻¹ (literalModelClock true γ⁻¹ A 4) (literalModelClock true γ⁻¹ A 3)
      zeroCausalCoeffs (arithmeticCoeffs (frontFirstGap γ A)) := by
  have h := actual_scalar_cross_contacts ho ha hd hγ true false f r
  rw [A_causal_coeffs,Z_causal_coeffs] at h
  rw [literalModelClock_rear,literalModelClock_rear]
  exact h.scalarMirror

#print axioms anchored_paid_shifted_moments
#print axioms actual_ZA_anchored_contacts
#print axioms actual_AZ_anchored_contacts

end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
