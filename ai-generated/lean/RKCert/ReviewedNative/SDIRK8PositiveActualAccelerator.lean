module

public import RKCert.ReviewedNative.SDIRK8SharedAcceleratorDefect
public import RKCert.ReviewedNative.SDIRK8NineMissingDefectSupport
public import RKCert.ReviewedNative.SDIRK8LegendreIndividualWeights
public import RKCert.ReviewedNative.GradedRowSingletonPower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Accelerator
open RKResearch GradedPathHeight GradedPathHeight.Profile GradedPathHeight.Words
open ShiftedWords CubicReads FrontRead RearRead DelayedRatio

variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

def leftShift (F : Frame A b g) (i : Fin 10) := shift A g (F.spine.node i)/g
def rightShift (F : Frame A b g) (i : Fin 10) := rearShift A g (F.rearSites i)/g

structure OriginalReads (F : Frame A b g) : Prop where
  front : ∀ i,let j := F.spine.node i
    let z := normalizedDefect A g j
    2*F.frontHead j=g^5*head (F.t/g) (leftShift F i) z ∧
    12*beta (F.t/g)*hop A g F.frontHead j=g^6*action (F.t/g) (leftShift F i) z
  rear : ∀ i,let j := F.rearSites i
    let z := normalizedDefect A g j
    2*F.rearHead j=g^5*b j*head (F.t/g) (rightShift F i) z ∧
    12*beta (F.t/g)*reverseStep A g F.rearHead j=g^6*b j*action (F.t/g) (rightShift F i) z

/-- Transport the affine equations to the two actual local readings.
The reverse scale-one hypothesis is on original output weights and
the same-stage original defect. -/
theorem actual_accelerator_reads (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (same : F.t=F.u)
    (unit : ∀i,b i*D2 A i=signedSecond A b i) : OriginalReads F := by
  let u := F.t/g
  have tEq : F.t=g*u := by dsimp only [u]; field_simp
  have uEq : F.u=g*u := same.symm.trans tEq
  have zEq (i : Fin s) : D2 A i=g^2*normalizedDefect A g i := by
    unfold normalizedDefect
    field_simp
  constructor
  · intro i
    let j := F.spine.node i
    have read := physical_readings (F.original_front_laws o lo ng hd (F.ends o lo ng hd)) j
      ng tEq (x:=leftShift F i) (z:=normalizedDefect A g j)
      (by dsimp only [leftShift,j];field_simp)
      (by rw [Frame.original_front_defect];simpa only [Pi.one_apply,mul_one] using zEq j)
    rw [F.genuine_front_head] at read
    simpa only [Pi.one_apply,mul_one] using read
  · intro i
    let j := F.rearSites i
    have read := physical_readings (F.original_rear_laws o lo ng hd) j
      ng uEq (x:=rightShift F i) (z:=normalizedDefect A g j)
      (by dsimp only [rightShift,j];field_simp)
      (by
        rw [Frame.original_rear_defect A b g (actual_first_signed o F.width.le lo g ng hd),←unit,zEq]
        ring)
    rw [F.genuine_rear_head] at read
    exact read

omit [CharZero K] in
private theorem front_read_liveness (F : Frame A b g) (e : F.Ends) :
    hop A g F.frontHead (F.spine.node 3)=0 ∧
    (F.frontHead (F.spine.node 3)≠0 → hop A g F.frontHead (F.spine.node 4)≠0) := by
  refine ⟨F.frontChain.closed 3 F.frontHead ?_,?_⟩
  · intro j hj
    by_contra live
    have p := e.front _ (F.alone j).1 live
    rw [(F.alone j).2.1] at p
    omega
  · intro live
    have r := F.cover.col_step (F.alone 3) (F.alone 4) e.front live (F.spine.edge 3)
    simpa only [fw,pow_one,hop,mat_apply] using r

omit [CharZero K] in
private theorem rear_read_liveness (F : Frame A b g) (e : F.Ends) :
    reverseStep A g F.rearHead (F.rearSites 3)=0 ∧
    (F.rearHead (F.rearSites 3)≠0 → reverseStep A g F.rearHead (F.rearSites 4)≠0) := by
  refine ⟨F.rearChain.closed 3 F.rearHead ?_,?_⟩
  · intro j hj
    by_contra live
    have p := (e.rear _ live).2
    rw [show F.cover.level (F.rearSites j)=(Frame.back j).val from (F.alone (Frame.back j)).2.1] at p
    change 9-j.val≤6 at p
    have := j.isLt
    omega
  · intro live
    rw [←row_one_is_step]
    have r := F.cover.row_step (F.alone 5) (F.alone 6) e.rear
      (show F.rearHead (F.spine.node 6)≠0 from live) (F.spine.edge 5)
    exact r

theorem actual_action_zero_and_progress (F : Frame A b g) (e : F.Ends) (ng : g≠0)
    (nβ : beta (F.t/g)≠0) (weights : ∀i,b i≠0) (v : OriginalReads F) :
    action (F.t/g) (leftShift F 3) (normalizedDefect A g (F.spine.node 3))=0 ∧
    action (F.t/g) (rightShift F 3) (normalizedDefect A g (F.rearSites 3))=0 ∧
    (head (F.t/g) (leftShift F 3) (normalizedDefect A g (F.spine.node 3))≠0 →
      action (F.t/g) (leftShift F 4) (normalizedDefect A g (F.spine.node 4))≠0) ∧
    (head (F.t/g) (rightShift F 3) (normalizedDefect A g (F.rearSites 3))≠0 →
      action (F.t/g) (rightShift F 4) (normalizedDefect A g (F.rearSites 4))≠0) := by
  have f := front_read_liveness F e
  have r := rear_read_liveness F e
  have f₃ := v.front 3
  have r₃ := v.rear 3
  have f₄ := v.front 4
  have r₄ := v.rear 4
  simp only at f₃ r₃ f₄ r₄
  have lz := f₃.2
  have rz := r₃.2
  rw [f.1,mul_zero] at lz
  rw [r.1,mul_zero] at rz
  refine ⟨(mul_eq_zero.mp lz.symm).resolve_left (pow_ne_zero 6 ng),
    (mul_eq_zero.mp rz.symm).resolve_left (mul_ne_zero (pow_ne_zero 6 ng) (weights _)),?_,?_⟩
  · intro h
    have live := f.2 (fun zero=>mul_ne_zero (pow_ne_zero 5 ng) h (by
      simpa only [zero,mul_zero] using f₃.1.symm))
    intro zero
    have q := f₄.2
    rw [zero,mul_zero] at q
    exact mul_ne_zero (mul_ne_zero (by norm_num : (12:K)≠0) nβ) live q
  · intro h
    have live := r.2 (fun zero=>mul_ne_zero (mul_ne_zero (pow_ne_zero 5 ng) (weights _)) h (by
      simpa only [zero,mul_zero] using r₃.1.symm))
    intro zero
    have q := r₄.2
    rw [zero,mul_zero] at q
    exact mul_ne_zero (mul_ne_zero (by norm_num : (12:K)≠0) nβ) live q

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Accelerator
