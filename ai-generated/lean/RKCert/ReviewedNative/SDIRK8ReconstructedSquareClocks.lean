module

public import RKCert.ReviewedNative.SDIRK8SingleVerticalMatrixEnds
public import RKCert.ReviewedNative.SDIRK8SingleVerticalLocalSquare
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.Fifth
open CausalFour FrontRead RearRead CubicReads GradedPathHeight ShiftedWords
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

def fiveClocks (g t a x : K) : Fin 5→K:=![g,g+t,g+2*t,a,x]
def computedDet (d : CellData) (g t a x : K) :=
  (FiveCoordinate.Local.localMatrix g (reconstructed d g t a x) (fiveClocks g t a x)).det

omit [CharZero K] in
theorem front_clocks (F : Frame A b g) (e : F.Ends) :
    (fun i=>nodes A (firstFive F.spine.node i))=
      fiveClocks g F.t (nodes A (F.spine.node 3)) (nodes A (F.spine.node 4)):=by
  funext i
  fin_cases i
  · have h:=F.frontChain.window.zero (1:Fin s→K)
    rw [FrontRead.first_hop] at h
    change nodes A (F.spine.node 0)-g*1=0 at h
    change nodes A (F.spine.node 0)=g
    exact sub_eq_zero.mp (by simpa only [mul_one] using h)
  · change nodes A (F.spine.node 1)=g+(nodes A (F.spine.node 1)-g)
    ring
  · change nodes A (F.spine.node 2)=g+2*F.t
    linear_combination e.front_clock
  · rfl
  · rfl

omit [CharZero K] in
theorem rear_clocks (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (e : F.Ends) :
    (fun i=>1-nodes A (firstFive F.rearSites i))=
      fiveClocks g F.u (1-nodes A (F.spine.node 6)) (1-nodes A (F.spine.node 5)):=by
  have every:=cover_full o F.width.le lo ng hd F.cover
  have sink:=top_sink F.cover every (F.alone 9).2.1
  have s₉:=(sink_data o F.width.le lo g ng hd sink).2
  funext i
  fin_cases i
  · change 1-nodes A (F.spine.node 9)=g
    rw [s₉]
    ring
  · change 1-nodes A (F.spine.node 8)=g+(1-g-nodes A (F.spine.node 8))
    ring
  · change 1-nodes A (F.spine.node 7)=g+2*F.u
    have h:=e.rear_clock
    change 1-g-nodes A (F.spine.node 7)=2*F.u at h
    linear_combination h
  · rfl
  · rfl

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.Fifth
