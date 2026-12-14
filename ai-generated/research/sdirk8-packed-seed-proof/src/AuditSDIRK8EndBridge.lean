module

public import AuditQuadraticFit
public import AuditSDIRK8ActualWordPackets
public import RKCert.ReviewedNative.SDIRK8EndBridge
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

public section

/-! Join the selected nodal and double moments to the two bounded
word packets. Only the lifted two-by-two middle comparison is assumed. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness

open ConstructorInternal (clocks vecAt z)
open IntegerPolyRootReplay (eval)
open IntegerPolyRootReplay.RationalResidue (qEval)
open SDIRK8WordPackets
open Graded (HasACWordOrder)
open scoped Matrix BigOperators

variable {K : Type*} [Field K] [CharZero K] {y : K}

theorem eval_selected_packet_moments (root : eval P y = 0) :
    PacketMoments (b y) (fun i => qEval (vecAt clocks i.val) y)
      (fun i => qEval (vecAt selectedDefect i.val) y) (qEval z y) := by
  let x (i : Fin 10) := qEval (vecAt clocks i.val) y
  let g (i : Fin 10) := qEval (vecAt selectedDefect i.val) y
  refine ⟨fun i => congrArg (fun q => qEval q y) (raw_selected_weight_reflected i),
    eval_selected_clock_reflected root, eval_selected_pure_moments root,
    eval_selected_one_defect_moments root, raw_double_moments (b := b y) (x := x)
      (g := g) (z := qEval z y) ?_⟩
  obtain ⟨zero, two⟩ := QuadraticFit.eval_selected_double_defects root
  intro j hj
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  · exact zero
  · exact eval_selected_odd_reflected_self_pair root g (n := 1) ⟨0,rfl⟩
  · exact two
  · exact eval_selected_odd_reflected_self_pair root g (n := 3) ⟨1,rfl⟩

theorem eval_selected_packet_actions (root : eval P y = 0) :
    PacketActions (B y) (fun i => qEval (vecAt clocks i.val) y)
      (fun i => qEval (vecAt selectedDefect i.val) y) := by
  let x (i : Fin 10) := qEval (vecAt clocks i.val) y
  let g (i : Fin 10) := qEval (vecAt selectedDefect i.val) y
  have x1 : powerCol x 1 = x := by funext i; exact pow_one _
  have x2 : powerCol x 2 = fun i => x i*x i := by funext i; exact pow_two _
  have g0 : defectCol x g 0 = g := by funext i; simp only [defectCol, pow_zero, mul_one]
  change PacketActions (B y) x g
  constructor
  · rw [powerCol_zero, x1]
    exact eval_selected_rowsum root
  · have h : B y *ᵥ x = fun i => ((1/2 : ℚ) : K)*(x i*x i+g i)-x i+x i :=
      eval_selected_profile_action root 1
    rw [x1, x2, g0, h]
    funext i
    simp only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Pi.smul_apply, smul_eq_mul,
      Pi.add_apply, sub_add_cancel]
  · have h : B y *ᵥ (fun i => x i*x i) =
        fun i => ((1/3 : ℚ) : K)*(x i*(x i*x i) +
          (x i+((1/2 : ℚ) : K)*(3-x i))*g i)-x i*x i+x i*x i :=
      eval_selected_profile_action root 2
    rw [x2, g0, h]
    funext i
    simp only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Pi.smul_apply, smul_eq_mul,
      Pi.add_apply, powerCol, defectCol]
    ring
  · have h : B y *ᵥ g = fun i => (((1/2 : ℚ) : K)*(3-x i)-1)*g i+g i :=
      eval_selected_profile_action root 3
    rw [g0, h]
    funext i
    simp only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Pi.smul_apply, smul_eq_mul,
      Pi.add_apply, defectCol]
    ring

private theorem paid_constant (root : eval P y = 0) :
    (∑ i : Fin 10, b y i *
      (qEval (vecAt selectedDefect i.rev.val) y*qEval (vecAt selectedDefect i.val) y)) = 0 := by
  simpa only [pow_zero, mul_one] using
    (eval_selected_packet_moments root).double 0 (by decide)

theorem eval_selected_end_packet_match (root : eval P y = 0)
    (C : CenterMatch (B y) (b y) (fun i => qEval (vecAt clocks i.val) y)
      (fun i => qEval (vecAt selectedDefect i.val) y) (qEval aSeed y)) :
    EndPacketMatch (B y) (b y) (fun i => qEval (vecAt clocks i.val) y) (qEval z y) :=
  endPacketMatch_of_center (eval_selected_packet_moments root) (eval_selected_packet_actions root)
    (fun u v => eval_selected_reflected_primitive_pull root (paid_constant root) u v) C

theorem eval_selected_hasACWordOrder_eight_of_center (root : eval P y = 0)
    (C : CenterMatch (B y) (b y) (fun i => qEval (vecAt clocks i.val) y)
      (fun i => qEval (vecAt selectedDefect i.val) y) (qEval aSeed y)) :
    HasACWordOrder 8 ((qEval z y)⁻¹ • B y) (b y) :=
  eval_selected_hasACWordOrder_eight root (paid_constant root)
    (eval_selected_end_packet_match root C)

#print axioms eval_selected_packet_moments
#print axioms eval_selected_packet_actions
#print axioms eval_selected_end_packet_match
#print axioms eval_selected_hasACWordOrder_eight_of_center

end RKResearch.Certified.SDIRK8ACWordWitness
