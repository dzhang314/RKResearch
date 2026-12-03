module

public import RKCert.ReviewedNative.SDIRK8SignedSingleResidual
public import RKCert.ReviewedNative.GradedPathHeightMarkedWords
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.RearRead
open ShiftedWords GradedPathHeight GradedPathHeight.Profile GradedPathHeight.Words
open scoped Matrix
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}
variable {D : Profile (edgeMatrix A g) b 7}

omit [CharZero K] in
theorem row_one_is_step (A : Matrix (Fin s) (Fin s) K) (g : K) (w : Fin s→K) :
    bw (edgeMatrix A g) 1 w=reverseStep A g w := by
  ext i
  rw [reverseStep_edges]
  simp only [bw,pow_one,Matrix.vecMul,dotProduct,mul_comm]

/-- On the original singleton at height five, the transpose first mark
is the negative of the ordinary slot-five centred read. The same row
restricts the true tall word; the carrier's own output weight may vanish. -/
theorem signed_feed_moment (o : HasOrder 8 A b) (width : s≤10) (low : A.IsLowerTriangular)
    (nz : g≠0) (hd : ∀ j,A j j=g) {z u k : Fin s} (seven : D.Alone 7 z) (six : D.Alone 6 u)
    (five : D.Alone 5 k) (tap : edgeMatrix A g u k≠0) :
    let N:=edgeMatrix A g
    let t:=rearShift A g u
    (N u k*b u)*(-oneRead N (nodes A) b 5 (nodes A u))=2*t*b k*(b ⬝ᵥ fw N 7 1) := by
  let N:=edgeMatrix A g
  let t:=rearShift A g u
  let f:=rearShift A g
  have all:=cover_full o width low nz hd D
  have term:=top_sink D all seven.2.1
  have hf:=fifth_feed_clock o width low nz hd seven six five.2.1 tap
  change f k=2*t at hf
  have h0 : f z=0:=by change 1-g-nodes A z=0;rw [(sink_data o width low g nz hd term).2,sub_self]
  have d1:=actual_first_signed o width low g nz hd
  have one (j : Fin s) : bw N 1 b j=f j*b j:=by rw [row_one_is_step A g,d1];rfl
  have two : bw N 2 b k=(N u k*b u)*t:=by
    rw [←bw_bw N 1 1 b,row_one_is_step A g (bw N 1 b),signed_fifth_read all seven six five.2.1,one,one,h0]
    change N z k*(0*b z)+N u k*(t*b u)=(N u k*b u)*t
    ring
  have clock : nodes A k-nodes A u= -t:=by
    change 1-g-nodes A k=2*(1-g-nodes A u) at hf
    change nodes A k-nodes A u= -(1-g-nodes A u)
    linear_combination -hf
  have atU : D.Row 6 (bw N 1 b):=D.row_power D.true_row
  have atK : D.Row 5 (bw N 2 b):=D.row_power D.true_row
  have centered : D.Row 5 (codiag (nodes A) (nodes A u) (bw N 1 b)):=
    D.mark_row atU (fun j aj lj=>by rw [six.2.2 j aj lj,sub_self])
  have column : D.Col 5 (fw N 5 1):=D.col_power (D.all_col 1) 5
  have mark : oneRead N (nodes A) b 5 (nodes A u)=
      codiag (nodes A) (nodes A u) (bw N 1 b) ⬝ᵥ fw N 5 1 := by
    change b ⬝ᵥ N^1 *ᵥ Words.diag (nodes A) (nodes A u) (fw N 5 1)=_
    rw [Matrix.dotProduct_mulVec]
    exact move_diag _ _ _ _
  change (N u k*b u)*(-oneRead N (nodes A) b 5 (nodes A u))=2*t*b k*(b ⬝ᵥ fw N 7 1)
  rw [mark,pop N b 1 (m:=2) (n:=5) (t:=7) (by decide),
    D.singleton_dot five centered column,D.singleton_dot five atK column,two]
  change (N u k*b u)*(-(bw N 1 b k*(nodes A k-nodes A u)*fw N 5 1 k))=
    2*t*b k*((N u k*b u*t)*fw N 5 1 k)
  rw [one,hf,clock]
  ring

end RKResearch.Certified.Graded.RearRead
