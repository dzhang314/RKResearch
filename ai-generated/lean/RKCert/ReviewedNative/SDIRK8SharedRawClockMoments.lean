module

public import RKCert.ReviewedNative.PairedCubicHomogeneousTrace
public import RKCert.ReviewedNative.SDIRK8FourthOccupationSymmetry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Primitive.Occupied

open RKResearch GradedPathHeight RegularClock RegularClock.FrontClock
open IntegerPolyRootReplay.Kronecker KroneckerSource SmallProjectiveCubicCut

variable {R : Type*} [CommRing R]

def sharedClockJ (g u : R) : R := FrontClock.square g (integralRows g u u 0) (integralRows g u u 1)
def sharedClockS (g u : R) : R := -FrontClock.linear g (integralRows g u u 0) (integralRows g u u 1)
def sharedClockT (g u : R) : R := FrontClock.constant (integralRows g u u 0) (integralRows g u u 1)

/-- The undivided original fourth-clock moments on a common opening.
This is not an assertion about the rank of the full three-row matrix. -/
theorem shared_clock_moments [Nontrivial R] (g u x y : R)
    (f : (integralRows g u u 0).eval ⟨g*x,1⟩ ⟨g*y,1⟩=0)
    (h : (integralRows g u u 1).eval ⟨g*x,1⟩ ⟨g*y,1⟩=0) :
    sharedClockJ g u*(x+y)=sharedClockS g u ∧ sharedClockJ g u*(x*y)=sharedClockT g u := by
  let r := integralRows g u u 0
  let t := integralRows g u u 1
  have rSym : r.xz=r.zx := by
    change (integralRows g u u 0).xz=(integralRows g u u 0).zx
    rw [←strictC_value]
    exact of_check g u strict_symmetry_check
  have tSym : t.xz=t.zx := by
    change (integralRows g u u 1).xz=(integralRows g u u 1).zx
    rw [←mixedC_value]
    exact of_check g u mixed_symmetry_check
  have rf : r.zz+g*r.xz*(x+y)+g^2*r.xx*(x*y)=0 := by
    change r.eval ⟨g*x,1⟩ ⟨g*y,1⟩=0 at f
    simp only [Bi.eval,mul_one,←rSym] at f
    linear_combination f
  have rt : t.zz+g*t.xz*(x+y)+g^2*t.xx*(x*y)=0 := by
    change t.eval ⟨g*x,1⟩ ⟨g*y,1⟩=0 at h
    simp only [Bi.eval,mul_one,←tSym] at h
    linear_combination h
  have eq := paired_clock_moments rf rt
  change FrontClock.square g r t*(x+y)= -FrontClock.linear g r t ∧ FrontClock.square g r t*(x*y)=FrontClock.constant r t
  unfold FrontClock.square FrontClock.linear FrontClock.constant
  rw [←rSym,←tSym]
  have c : r.xz*t.xz+r.zz*t.xx-t.xz*r.xz-t.zz*r.xx=r.zz*t.xx-t.zz*r.xx := by ring
  rw [c]
  simpa only [neg_mul] using eq

variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem actual_shared_clock_moments (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g) (same : F.u/g=F.t/g) :
    let u := F.t/g
    let x := nodes A (F.spine.node 3)/g
    let y := (1-nodes A (F.spine.node 6))/g
    sharedClockJ g u*(x+y)=sharedClockS g u ∧ sharedClockJ g u*(x*y)=sharedClockT g u := by
  let x := nodes A (F.spine.node 3)/g
  let y := (1-nodes A (F.spine.node 6))/g
  have hx : g*x=nodes A (F.spine.node 3) := by dsimp only [x];field_simp
  have hy : g*y=1-nodes A (F.spine.node 6) := by dsimp only [y];field_simp
  apply shared_clock_moments g (F.t/g) x y
  · rw [hx,hy]
    have eq := paid_integral_rows F o lo ng hd (0:Fin 3)
    rwa [same] at eq
  · rw [hx,hy]
    have eq := paid_integral_rows F o lo ng hd (1:Fin 3)
    rwa [same] at eq

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Primitive.Occupied
