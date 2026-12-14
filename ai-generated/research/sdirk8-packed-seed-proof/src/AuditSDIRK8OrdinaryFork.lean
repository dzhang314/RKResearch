module

public import AuditSDIRK8ForkPhysical
public import AuditSDIRK8ActualWordPackets
import RKCert.ReviewedNative.FiniteScaledOrderCheck
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

public section

namespace RKResearch.Certified.SDIRK8ACWordWitness

open ConstructorInternal (clocks vecAt z)
open IntegerPolyRootReplay (eval)
open IntegerPolyRootReplay.RationalResidue (qEval)
open RKResearch FiniteRootedTree
open scoped BigOperators FiniteRootedTree Matrix

private def twig : FiniteRootedTree := .leaf ◂ .leaf

def fork5 : FiniteRootedTree := (.leaf ◂ twig) ◂ twig

private theorem fork5_size : (fork5.order : ℕ) = 5 := by decide +kernel
private theorem fork5_factorial : (fork5.factorial : ℕ) = 20 := by decide +kernel

variable {K : Type*} [Field K] [CharZero K] {y : K}

omit [CharZero K] in
private theorem fork_column (A : Matrix (Fin 10) (Fin 10) K) :
    Φ fork5 A = fun i => (A *ᵥ (A *ᵥ (1 : Fin 10 → K))) i ^ 2 := by
  simp only [fork5, twig, Φ, one_mul]
  funext i
  exact (pow_two _).symm

/-- The known actions and two paid moments convert the unreflected square
into the ordinary fork defect. No long word is used. -/
theorem eval_selected_fork_gap (root : eval P y = 0) :
    (20 : K)*(b y ⬝ᵥ Φ fork5 (B y)) - qEval z y ^ 4 = 5*ForkGate.ordinarySquare y := by
  let x (i : Fin 10) := qEval (vecAt clocks i.val) y
  let g (i : Fin 10) := qEval (vecAt selectedDefect i.val) y
  have h : B y *ᵥ x = fun i => ((1/2 : ℚ) : K)*(x i*x i+g i)-x i+x i :=
    eval_selected_profile_action root 1
  have hx : B y *ᵥ x = fun i => (x i^2+g i)/2 := by
    rw [h]
    funext i
    rw [sub_add_cancel, pow_two]
    norm_num [Rat.cast_div]; ring
  have pure := eval_selected_pure_moments root 4 (by decide)
  have mixed := eval_selected_one_defect_moments root 2 (by decide)
  change (∑ i : Fin 10, b y i*x i^4) = qEval z y ^ 4 / (5 : K) at pure
  change (∑ i : Fin 10, b y i*g i*x i^2) = 0 at mixed
  rw [fork_column, eval_selected_rowsum root, show (fun i => qEval (vecAt clocks i.val) y) = x from rfl, hx]
  change 20*(∑ i : Fin 10, b y i*((x i^2+g i)/2)^2)-qEval z y ^ 4 =
    5*(∑ i : Fin 10, b y i*(g i)^2)
  have hsum : (20 : K)*(∑ i : Fin 10, b y i*((x i^2+g i)/2)^2) =
      5*(∑ i : Fin 10, b y i*x i^4)+10*(∑ i : Fin 10, b y i*g i*x i^2)+
        5*(∑ i : Fin 10, b y i*(g i)^2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [hsum, pure, mixed]
  ring

theorem eval_selected_ordinary_fork_fails (root : eval P y = 0) :
    (20 : K)*(b y ⬝ᵥ Φ fork5 ((qEval z y)⁻¹ • B y)) ≠ 1 := by
  intro paid
  have he : (20 : K)*(b y ⬝ᵥ Φ fork5 (B y)) = qEval z y ^ 4 := by
    have eqB : B y = qEval z y • ((qEval z y)⁻¹ • B y) := by
      rw [smul_smul, mul_inv_cancel₀ (eval_selected_z_ne_zero root), one_smul]
    conv_lhs => rw [eqB]
    rw [RKResearch.Certified.Φ_matrix_smul, fork5_size, dotProduct_smul, smul_eq_mul,
      mul_left_comm, paid, mul_one]
  have h := eval_selected_fork_gap root
  rw [he, sub_self] at h
  exact (mul_ne_zero (by norm_num : (5 : K) ≠ 0) (ForkGate.ordinarySquare_ne_zero root)) h.symm

theorem eval_selected_not_order_five (root : eval P y = 0) :
    ¬ HasOrder 5 ((qEval z y)⁻¹ • B y) (b y) := by
  intro h
  have paid := h fork5 (by decide +kernel)
  exact eval_selected_ordinary_fork_fails root (by simpa only [fork5_factorial, Nat.cast_ofNat] using paid)

#print axioms eval_selected_not_order_five
end RKResearch.Certified.SDIRK8ACWordWitness
