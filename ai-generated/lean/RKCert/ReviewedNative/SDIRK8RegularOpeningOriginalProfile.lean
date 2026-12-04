module

public import RKCert.ReviewedNative.SDIRK8RegularOpeningDiscriminantCircuit
public import RKCert.ReviewedNative.SDIRK8RegularOpeningOriginalReflection
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening

open RKResearch ShiftedWords GradedPathHeight RegularClock RegularClock.FrontClock
open RegularClock.FrontClock.Split337 Primitive.Occupied

variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem actual_regular_discriminant_zero (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (shared : F.u/g=F.t/g) (off : carrier g (F.t/g)≠0) :
    regularValue g (F.t/g)=0 := by
  let u := F.t/g
  let x := nodes A (F.spine.node 3)/g
  let y := (1-nodes A (F.spine.node 6))/g
  have yx : x=y := by dsimp only [x,y];rw [actual_fourths_reflect F o lo ng hd shared off]
  obtain ⟨sum_eq,prod_eq⟩ := actual_shared_clock_moments F o lo ng hd shared
  change sharedClockJ g u*(x+y)=sharedClockS g u at sum_eq
  change sharedClockJ g u*(x*y)=sharedClockT g u at prod_eq
  have z : sharedClockS g u^2-4*sharedClockT g u*sharedClockJ g u=0 := by
    rw [←sum_eq,←prod_eq,yx]
    ring
  have live : (3211264:K)*g^2*guard g u^4≠0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 ng))
      (pow_ne_zero 4 (actual_guard_nonzero F o lo ng hd shared))
  have row := (regular_discriminant g u).symm.trans z
  exact (mul_eq_zero.mp row).resolve_left live

/-- Off the repeated component, the negative scale leaves just these
three scalar equations, without any fourth-clock occupancy split. -/
theorem actual_regular_negative_profile (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (dirty : ∀i,monomialStageDefect A 1 i≠0) (shared : F.u/g=F.t/g)
    (off : carrier g (F.t/g)≠0) (f : Fit F) (negative : f.lam=-1) :
    tensorRead g (F.t/g) evenData=0 ∧ regularValue g (F.t/g)=0 ∧
      negativeTrace g (F.t/g)=0 :=
  ⟨(negative_even_and_p2 F o lo ng hd dirty shared f negative).1,
    actual_regular_discriminant_zero F o lo ng hd shared off,
    negative_physical_trace_zero F o lo ng hd dirty shared f negative⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening
