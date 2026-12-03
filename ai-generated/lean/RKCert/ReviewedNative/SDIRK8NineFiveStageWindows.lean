module

public import RKCert.ReviewedNative.SDIRK8NineActiveChainFrame
public import RKCert.ReviewedNative.SDIRK8OneEndedNoLoss

@[expose] public section

/-! On the full nine-edge chain no accelerated input, even at a trial
shift, can miss the first five sites in its own orientation. The same
scalar obstruction at five slots applies; the clock sites are now the
actual first or last five singletons of the ten-stage chain. -/
namespace RKResearch.Certified.Graded.DepthNine.Frame
open GradedPathHeight ShiftedWords ShiftedWords.Mirror ShiftedProbes DepthEight
open DepthEight.Accelerated DepthEight.LostHead
open scoped Matrix
variable {K : Type*} [Field K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

private def topSite (j : Fin 4) : Fin 10 := ⟨5+j.val,by have :=j.isLt;omega⟩
private def bottomSite (j : Fin 4) : Fin 10 := ⟨4-j.val,by omega⟩

theorem allowed_site (F : DepthNine.Frame A b g) (j : Fin 10) (mark : Bool) :
    Allowed F.cover j.val (middleSlot g (nodes A (F.spine.node j)) mark) := by
  cases mark with
  | false=>rfl
  | true=>intro i ai e;exact congrArg (nodes A) ((F.alone j).2.2 i ai e)

variable [CharZero K]

theorem fronts_on_five (F : DepthNine.Frame A b g) (o : HasOrder 8 A b) (ng : g≠0) (t : K) :
    ¬F.cover.Col 5 (high A g t) := by
  intro lost
  apply no_obstruction g t ng
  let c : Fin 4→K:=fun j=>nodes A (F.spine.node (topSite j))
  apply three_legal (q:=0) (c:=c) ng
  intro f _
  let w:=five g c f
  have allow (j : Fin 4):=F.allowed_site (topSite j) (f j)
  have slots : Slots F.cover 5 w:=⟨allow 0,allow 1,allow 2,allow 3,rfl,trivial⟩
  have out:=advance_scan F.cover w slots lost
  rw [←read_scan]
  change Accelerated.oneRead g t w=0
  rw [←front_paid o _ _ _ (by change 5≤5;decide),read_run]
  exact separate_dot F.cover out F.cover.true_row (by change 9<5+5;decide)

theorem rears_on_five (F : DepthNine.Frame A b g) (o : HasOrder 8 A b) (ng : g≠0) (t : K) :
    ¬F.cover.Row 4 (low A b g t) := by
  intro lost
  apply no_obstruction g t ng
  let c : Fin 4→K:=fun j=>nodes A (F.spine.node (bottomSite j))
  apply three_legal (q:=0) (c:=fun j=>1-c j) ng
  intro f _
  let w:=five g (fun j=>1-c j) f
  have allow (j : Fin 4):=F.allowed_site (bottomSite j) (f j)
  have slots : Slots F.cover 0 (reverse w):=by
    change Slots F.cover 0 (reverse (five g (fun j=>1-c j) f))
    rw [rev_five]
    exact ⟨rfl,allow 3,allow 2,allow 1,allow 0,trivial⟩
  have out:=advance_scan F.cover (reverse w) slots (F.cover.all_col (1:Fin s→K))
  have len : (reverse w).length=5:=(reverse_length w).trans rfl
  rw [←read_scan]
  change Accelerated.oneRead g t w=0
  rw [rear_paid o _ _ _ (by change 5≤5;decide),
    separate_dot F.cover out lost (by rw [len];decide),mul_zero]

end RKResearch.Certified.Graded.DepthNine.Frame
