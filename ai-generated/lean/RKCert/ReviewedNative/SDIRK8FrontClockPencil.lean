module

public import RKCert.ReviewedNative.SDIRK8PrimitiveClockRows

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock
open SmallProjectiveCubicCut GradedPathHeight
variable {R : Type*} [CommRing R]

/-- The determinant of the two affine equations in the rear clock, written
as a polynomial in the full front clock normalized by the diagonal. -/
def constant (r t : Bi R) := r.zz*t.zx-t.zz*r.zx
def linear (g : R) (r t : Bi R) := g*(r.xz*t.zx+r.zz*t.xx-t.xz*r.zx-t.zz*r.xx)
def square (g : R) (r t : Bi R) := g^2*(r.xz*t.xx-t.xz*r.xx)

theorem necessary (g x d : R) (r t : Bi R)
    (hr : r.eval ⟨g*x,1⟩ ⟨d,1⟩=0) (ht : t.eval ⟨g*x,1⟩ ⟨d,1⟩=0) :
    constant r t+linear g r t*x+square g r t*x^2=0 := by
  unfold constant linear square
  unfold Bi.eval at hr ht
  linear_combination (t.zx+t.xx*g*x)*hr-(r.zx+r.xx*g*x)*ht

variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K}
variable {b : Fin s→K} {g : K}

/-- Neither either opening's slope nor any clock-row minor must be nonzero. -/
theorem original (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) :
    let r:=integralRows g (F.t/g) (F.u/g) 0; let t:=integralRows g (F.t/g) (F.u/g) 1
    let x:=nodes A (F.spine.node 3)/g
    constant r t+linear g r t*x+square g r t*x^2=0 := by
  apply necessary _ _ (1-nodes A (F.spine.node 6))
  all_goals
    rw [show g*(nodes A (F.spine.node 3)/g)=nodes A (F.spine.node 3) by field_simp]
    apply paid_integral_rows F o lo ng hd

end RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock
