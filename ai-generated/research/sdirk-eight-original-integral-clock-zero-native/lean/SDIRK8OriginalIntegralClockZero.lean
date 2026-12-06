module

public import RKCert.ReviewedNative.SDIRK8RegularIntegralClockCore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! The original integral cofactor zero is independent of every
ratio guard. Separate this physical half of the older conjunction
from the heavy general vertical-end exclusion. -/
namespace RKResearch.Certified.Graded.DepthNine.RegularClock
open DepthEight.MarkedCell GradedPathHeight.MiddlePencil SmallProjectiveCubicCut
open ShiftedWords GradedPathHeight

variable {K : Type*} [Field K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K}
variable {b : Fin s→K} {g : K}

private theorem exposeCells (g U V : K) (ng : g≠0) (M : Fin 3→Fin 3→Cell)
    (ops : List (Letter K)) (h : ∀i j,40320*rawCells g (g*U) (g*V) ops i j=g^6*value (M i j) g U V) :
    intCells M g U V=mulNine (40320/g^6) (blocks g (g*U) (g*V) ops) := by
  have eq : (fun i j=>value (M i j) g U V)=mulNine (40320/g^6) (rawCells g (g*U) (g*V) ops):=by
    funext i j
    change _=(40320/g^6)*_
    field_simp [ng]
    linear_combination -(h i j)
  rw [intCells,blocks,eq,reflected_mul]

variable [CharZero K]

/-- The original integral cofactor vanishes even if the primitive
ratio guard or every maximal minor is zero. -/
theorem original_integral_zero (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g) :
    integralCofactor g (F.t/g) (F.u/g)=0 := by
  let U:=F.t/g
  let V:=F.u/g
  have x : g*U=F.t:=by dsimp only [U];field_simp
  have y : g*V=F.u:=by dsimp only [V];field_simp
  have z:=paid_rows F o (F.ends o lo ng hd)
  change Segre.gate (strictForm (intCells cellsStrict g U V))
    (mixedForm (intCells cellsMass g U V) (intCells cellsStrict g U V))
    (mixedForm (intCells cellsClock g U V) (intCells cellsStrict g U V))=0
  apply cofactor_zero _ _ _ (nodes A (F.spine.node 3)) (1-nodes A (F.spine.node 6))
  rw [exposeCells g U V ng cellsMass [] (nativeMass g U V),
    exposeCells g U V ng cellsClock [.mark 0] (nativeClock g U V),
    exposeCells g U V ng cellsStrict [.hop g] (nativeStrict g U V),x,y]
  simp only [shifted_mul]
  exact scaled_gates _ _ _ _ z

end RKResearch.Certified.Graded.DepthNine.RegularClock
