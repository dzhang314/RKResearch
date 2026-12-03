module

public import RKCert.ReviewedNative.SDIRK8OneEndedAcceleratedRead
public import RKCert.ReviewedNative.GradedSupportWordScan
public import RKCert.ReviewedNative.SDIRK8AcceleratedMiddleMasks

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.LostHead
open GradedPathHeight ShiftedWords ShiftedWords.Mirror ShiftedProbes Accelerated
open scoped Matrix
variable {K : Type*} [Field K]

/-- Only heights 4 through 7 are considered as mark sites. The last
of the five real remaining slots is kept strict. -/
def five (g : K) (c : Fin 4→K) (f : Fin 4→Bool) : List (Letter K) :=
  [middleSlot g (c 0) (f 0),middleSlot g (c 1) (f 1),middleSlot g (c 2) (f 2),
    middleSlot g (c 3) (f 3),.hop g]

def leftSite (j : Fin 4) : Fin 9 := ⟨4+j.val,by have := j.isLt;omega⟩
def rightSite (j : Fin 4) : Fin 9 := ⟨4-j.val,by omega⟩

private theorem rev_cons (g c : K) (f : Bool) (w : List (Letter K)) :
    reverse (middleSlot g (1-c) f::w)=reverse w++[middleSlot g c f] := by
  cases f with
  | false=>rfl
  | true=>change reverse w++[Letter.mark (1-(1-c))]=reverse w++[Letter.mark c];rw [sub_sub_cancel]

theorem rev_five (g : K) (c : Fin 4→K) (f : Fin 4→Bool) :
    reverse (five g (fun j=>1-c j) f)=
      [.hop g,middleSlot g (c 3) (f 3),middleSlot g (c 2) (f 2),middleSlot g (c 1) (f 1),
        middleSlot g (c 0) (f 0)] := by
  simp only [five,rev_cons,reverse,List.nil_append,List.cons_append]

variable [CharZero K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem forward_zeros (F : Frame A b g) (ord : HasOrder 8 A b) (t : K) {m : Fin 9}
    (D : Profile (edgeMatrix A g) b 8) (other : ∀j : Fin 9,j≠m → D.Alone j.val (F.spine.node j))
    (loss : D.Col 4 (high A g t)) (f : Fin 4→Bool)
    (permit : ∀j,f j=true → leftSite j≠m) :
    Accelerated.oneRead g t (five g (fun j=>nodes A (F.spine.node (leftSite j))) f)=0 := by
  let w:=five g (fun j=>nodes A (F.spine.node (leftSite j))) f
  have allow (j : Fin 4):=F.allowed_slot D other (leftSite j) (f j) (permit j)
  have ok : Slots D 4 w:=⟨allow 0,allow 1,allow 2,allow 3,rfl,trivial⟩
  have out:=advance_scan D w ok loss
  rw [←front_paid ord _ _ _ (by change 5≤5;decide),read_run]
  exact separate_dot D out D.true_row (by change 8<4+5;decide)

theorem rear_zeros (F : Frame A b g) (ord : HasOrder 8 A b) (t : K) {m : Fin 9}
    (D : Profile (edgeMatrix A g) b 8) (other : ∀j : Fin 9,j≠m → D.Alone j.val (F.spine.node j))
    (loss : D.Row 4 (low A b g t)) (f : Fin 4→Bool)
    (permit : ∀j,f j=true → rightSite j≠m) :
    Accelerated.oneRead g t (five g (fun j=>1-nodes A (F.spine.node (rightSite j))) f)=0 := by
  let c:=fun j=>nodes A (F.spine.node (rightSite j))
  let w:=five g (fun j=>1-c j) f
  have allow (j : Fin 4):=F.allowed_slot D other (rightSite j) (f j) (permit j)
  have ok : Slots D 0 (reverse w):=by
    change Slots D 0 (reverse (five g (fun j=>1-c j) f))
    rw [rev_five]
    exact ⟨rfl,allow 3,allow 2,allow 1,allow 0,trivial⟩
  have out:=advance_scan D (reverse w) ok (D.all_col (1:Fin s→K))
  have len : (reverse w).length=5:=(reverse_length w).trans rfl
  change Accelerated.oneRead g t w=0
  rw [rear_paid ord _ _ _ (by change 5≤5;decide),
    separate_dot D out loss (by rw [len];decide),mul_zero]

end RKResearch.Certified.Graded.DepthEight.LostHead
