module

public import RKCert.ReviewedNative.GradedShiftedProductTrace
public import RKCert.ReviewedNative.GradedSingletonWordCovariance
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ShiftedProbes
open ShiftedWords GradedPathHeight GradedPathHeight.Decorations
open scoped Matrix
variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K]

/-- The typed shifted-word operator is the original unscaled stage column. -/
theorem run_column (A : Matrix I I K) (g : K) (w : List (Option K)) (v : I→K) :
    run A (w.map (markCode g)) v=column (edgeMatrix A g) (nodes A) w v := by
  induction w generalizing v with
  | nil=>rfl
  | cons a w ih=>
    change run A (w.map _) (act A (markCode g a) v)=_
    rw [ih]
    cases a with
    | none=>rw [markCode,act_hop];rfl
    | some z=>rw [markCode,act_mark];rfl

def squareTrace (a d : K) (u v post : List (Letter K)) :=
  a^2*pairTrace u u post-2*a*d*pairTrace u v post+d^2*pairTrace v v post

omit [DecidableEq I] in
theorem square_trace [CharZero K] {A : Matrix I I K} {b : I→K} {p : ℕ} (o : HasOrder p A b)
    (a d : K) (u v post : List (Letter K)) (m : ℕ) (hu : u.length≤m) (hv : v.length≤m)
    (pay : 1+m+m+post.length≤p) :
    let x:=a • run A u (1:I→K)-d • run A v (1:I→K)
    reading A b post (x*x)=squareTrace a d u v post := by
  dsimp only
  let x:=run A u (1:I→K)
  let y:=run A v (1:I→K)
  have e : (a • x-d • y)*(a • x-d • y)=
      (a^2) • (x*x)-(2*a*d) • (x*y)+(d^2) • (y*y):=by
    funext i
    simp only [Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  change reading A b post ((a • x-d • y)*(a • x-d • y))=_
  rw [e,map_add,map_sub,map_smul,map_smul,map_smul]
  simp only [smul_eq_mul,x,y,squareTrace]
  rw [product_trace o u u post (by omega),product_trace o u v post (by omega),product_trace o v v post (by omega)]

end RKResearch.Certified.Graded.ShiftedProbes
