module

public import RKCert.ReviewedNative.SDIRK8TwoEndedAccelerators
public import RKCert.ReviewedNative.SDIRK8SignedFirstFeedMoment

import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.Accelerated
open GradedPathHeight GradedPathHeight.Profile GradedPathHeight.Words ShiftedWords CubicReads RearRead
open scoped Matrix
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem low_support {H : ℕ} (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀k,A k k=g) (D : Profile (edgeMatrix A g) b (H+3)) {z u i}
    (top : D.Alone (H+3) z) (near : D.Alone (H+2) u) (third : D.Alone (H+1) i)
    (walk : Steps (edgeMatrix A g) b 2 i) : D.Row H (low A b g (rearShift A g u)) := by
  let t:=rearShift A g u
  let M:=reverseStep A g
  let N:=edgeMatrix A g
  have d1:=actual_first_signed o w lo g ng hd
  have m1 (v : Fin s) : M b v=rearShift A g v*b v:=by
    change reverseStep A g b v=_
    rw [d1]
    rfl
  have once : D.Row (H+2) (M b):=by
    rw [←row_one_is_step A g b]
    exact D.row_power (n:=1) D.true_row
  have twice : D.Row (H+1) (M (M b)):=by
    rw [←row_one_is_step A g (M b)]
    exact D.row_power (n:=1) once
  have mark : D.Row (H+1) (fun k=>M b k*((1-nodes A k)-(g+t))):=by
    apply D.mark_row once
    intro k _ lev
    rw [near.2.2 k (cover_full o w lo ng hd D _) lev]
    unfold t rearShift
    ring
  have all:=cover_full o w lo ng hd D
  have S:=top_sink D all top.2.1
  have U:=before_top_only o w lo ng hd D all top near.2.1
  have W:=true_two_receivers (H:=H+1) D all top near third.2.1 walk
  have clock:=W.clock o w lo ng hd S U
  change rearShift A g i=2*t at clock
  have res:=(W.residual o w lo ng hd S U).1
  change (N u i*b u)*feedCoefficient g t=2*g^2*t*(3*t-2*g)*b i at res
  have hz : rearShift A g z=0:=by unfold rearShift;rw [(sink_data o w lo g ng hd S).2,sub_self]
  have mm : M (M b) i=N u i*(t*b u):=by
    change reverseStep A g (M b) i=_
    rw [W.action U.1.symm,m1 z,m1 u,hz,zero_mul,mul_zero,zero_add]
  apply D.advance_row third mark twice
  change slope g t*(M b i*((1-nodes A i)-(g+t)))=feedCoefficient g t*M (M b) i
  have cm : (1-nodes A i)-(g+t)=t:=by
    change 1-g-nodes A i=2*t at clock
    linear_combination clock
  rw [mm,m1,clock,cm]
  unfold slope
  linear_combination -t*res

end RKResearch.Certified.Graded.DepthEight.Accelerated
