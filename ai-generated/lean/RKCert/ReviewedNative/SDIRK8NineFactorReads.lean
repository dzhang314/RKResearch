module

public import RKCert.ReviewedNative.SDIRK8NineMissingDefectSupport
public import RKCert.ReviewedNative.SDIRK8NinePureMarkRepresentation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! Exact opening defect coefficients, not just their nonvanishing.
An unrelated opposite end need not have an equal-tap block. -/
namespace RKResearch.Certified.Graded.DepthNine.Frame
open GradedPathHeight ShiftedWords FrontRead RearRead DepthEight.Accelerated CubicReads DelayedRatio
open scoped Matrix
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

def FourReads (p : Fin 10→Fin s) (v z : Fin s→K) (g t : K) : Prop :=
  v (p 0)=Factor g t 0*z (p 0) ∧ v (p 1)=Factor g t 1*z (p 1) ∧
  v (p 2)=Factor g t 2*z (p 2) ∧ v (p 3)=Factor g t 3*z (p 3)

theorem exact_front_factors (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (h : F.Ends) (lost : F.frontHead (F.spine.node 3)=0) :
    FourReads F.spine.node (D2 A) 1 g F.t := by
  rw [←original_front_defect A g]
  have start:=F.frontChain.window.zero (1:Fin s→K)
  rw [first_hop] at start
  refine four_defect_reads F.frontChain.window g F.t start ?_ ?_ ?_
    (F.original_front_laws o lo ng hd h).seed (F.front_missing_balanced o lo ng hd h lost)
  · change nodes A (F.spine.node 1)-g*1=F.t
    rw [mul_one]
    rfl
  · change nodes A (F.spine.node 2)-g*1=2*F.t
    rw [mul_one]
    exact h.front_clock
  · change nodes A (F.spine.node 3)-g*1=3*F.t
    rw [mul_one]
    exact F.front_missing_clock o lo ng hd h lost

theorem exact_rear_factors (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (h : F.Ends) (lost : F.rearHead (F.spine.node 6)=0) :
    FourReads F.rearSites (signedSecond A b) b g F.u := by
  have every:=cover_full o F.width.le lo ng hd F.cover
  have sink:=top_sink F.cover every (F.alone 9).2.1
  have close : rearShift A g (F.spine.node 9)=0:=by
    change 1-g-nodes A (F.spine.node 9)=0
    rw [(sink_data o F.width.le lo g ng hd sink).2,sub_self]
  rw [←original_rear_defect A b g (actual_first_signed o F.width.le lo g ng hd)]
  exact four_defect_reads F.rearChain.window g F.u close (show rearShift A g (F.rearSites 1)=F.u from rfl)
    h.rear_clock (F.rear_missing_clock o lo ng hd h lost)
    (F.original_rear_laws o lo ng hd).seed (F.rear_missing_balanced o lo ng hd h lost)

omit [CharZero K] in
/-- Two actual opening reads always hold. They use no lost head or
balancing on these two rows. -/
theorem first_two_ordinary_defects (F : Frame A b g) :
    D2 A (F.spine.node 0)=g^2 ∧ D2 A (F.spine.node 1)=g^2+2*g*F.t-F.t^2 := by
  have w:=F.frontChain.window
  have h0:=w.zero (1:Fin s→K)
  rw [first_hop] at h0
  have h1 : shift A g (F.spine.node 1)=F.t:=by
    change nodes A (F.spine.node 1)-g*1=F.t
    rw [mul_one]
    rfl
  rw [←original_front_defect A g]
  have dz : hop A g (hop A g 1) (F.spine.node 1)=0:=by rw [w.one,w.zero,mul_zero]
  simp only [rawDefect,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,Pi.one_apply,
    h0,h1,w.zero,dz]
  constructor <;> ring

omit [CharZero K] in
theorem two_zero_weights_of_undetected (F : Frame A b g) (ng : g≠0) (live : g^2+2*g*F.t-F.t^2≠0)
    (undetected : b*D2 A=0) : b (F.spine.node 0)=0 ∧ b (F.spine.node 1)=0 := by
  obtain ⟨a,c⟩:=F.first_two_ordinary_defects
  have force (i : Fin s) (di : D2 A i≠0) : b i=0:=
    (mul_eq_zero.mp (show b i*D2 A i=0 from congrFun undetected i)).resolve_right di
  exact ⟨force _ (a.trans_ne (pow_ne_zero _ ng)),force _ (c.trans_ne live)⟩

end RKResearch.Certified.Graded.DepthNine.Frame
