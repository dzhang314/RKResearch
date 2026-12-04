module

public import RKCert.ReviewedNative.SDIRK8RegularOpeningReflectionCircuit
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening

open RKResearch ShiftedWords GradedPathHeight RegularClock RegularClock.FrontClock
open RegularClock.FrontClock.Split337

variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem actual_guard_nonzero (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (shared : F.u/g=F.t/g) : guard g (F.t/g)≠0 := by
  have walk : ∃j,Steps (edgeMatrix A g) b 9 j :=
    ⟨F.spine.node 0,F.spine.node 1,F.spine.edge 0,F.spine.node 2,F.spine.edge 1,
      F.spine.node 3,F.spine.edge 2,F.spine.node 4,F.spine.edge 3,F.spine.node 5,
      F.spine.edge 4,F.spine.node 6,F.spine.edge 5,F.spine.node 7,F.spine.edge 6,
      F.spine.node 8,F.spine.edge 7,F.spine.node 9,F.spine.edge 8,F.spine.terminal⟩
  have nz := ratioGuard_ne o F.width.le lo ng hd walk F
  rw [shared] at nz
  have sq : ratioGuard g (F.t/g) (F.t/g)=(guard g (F.t/g))^2 := by
    unfold ratioGuard guard
    ring
  intro bad
  apply nz
  rw [sq,bad]
  norm_num

/-- Off the repeated carrier, the original fourth clocks reflect.
The guard for this fact does not use any individual defect. -/
theorem actual_fourths_reflect (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (shared : F.u/g=F.t/g) (off : carrier g (F.t/g)≠0) :
    nodes A (F.spine.node 3)=1-nodes A (F.spine.node 6) := by
  have e := paid_integral_rows F o lo ng hd (1:Fin 3)
  have f := paid_integral_rows F o lo ng hd (2:Fin 3)
  rw [shared] at e f
  have h := anti_row g (F.t/g) (nodes A (F.spine.node 3)) (1-nodes A (F.spine.node 6))
  rw [e,f,mul_zero,sub_zero] at h
  have nz := mul_ne_zero (mul_ne_zero (by norm_num : (-112:K)≠0)
    (actual_guard_nonzero F o lo ng hd shared)) off
  exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left nz)

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening
