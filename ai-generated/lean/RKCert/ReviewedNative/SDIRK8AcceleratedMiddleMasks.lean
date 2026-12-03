module

public import RKCert.ReviewedNative.SDIRK8AcceleratedSpineEnds

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight
open GradedPathHeight ShiftedWords ShiftedProbes Accelerated
open scoped Matrix
variable {K : Type*} [Field K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

def middleSlot (g c : K) : Bool→Letter K
  | false=>.hop g
  | true=>.mark c

def Frame.middleWord (F : Frame A b g) (p q r : Bool) : List (Letter K) :=
  [middleSlot g (nodes A (F.spine.node 3)) p,middleSlot g (nodes A (F.spine.node 4)) q,
    middleSlot g (nodes A (F.spine.node 5)) r]

/-- Only the singleton-clock slots may be replaced. For every designated
central doubleton, four masks satisfy these three implications. -/
def Permitted (m : Fin 9) (p q r : Bool) :=
  (p=true → (3:Fin 9)≠m) ∧ (q=true → (4:Fin 9)≠m) ∧ (r=true → (5:Fin 9)≠m)

theorem Frame.allowed_slot (F : Frame A b g) {m : Fin 9} (D : Profile (edgeMatrix A g) b 8)
    (other : ∀t : Fin 9,t≠m → D.Alone t.val (F.spine.node t))
    (k : Fin 9) (p : Bool) (ok : p=true → k≠m) :
    Allowed D k.val (middleSlot g (nodes A (F.spine.node k)) p) := by
  cases p with
  | false=>rfl
  | true=>intro i ai hi;exact congrArg (nodes A) ((other k (ok rfl)).2.2 i ai hi)

variable [CharZero K]

theorem Frame.middle_word_zero (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀k,A k k=g) {m : Fin 9} (l : 3≤m.val) (h : m.val≤5)
    (D : Profile (edgeMatrix A g) b 8) (other : ∀t : Fin 9,t≠m → D.Alone t.val (F.spine.node t))
    (p q r : Bool) (ok : Permitted m p q r) :
    trace g F.leftShift F.rightShift (F.middleWord p q r)=0 := by
  have cuts:=F.end_controls o lo ng hd l h D other
  rw [←trace_true o _ _ _ _ (show (F.middleWord p q r).length≤3 by change 3≤3;decide)]
  exact three_slot_zero (k:=3) D cuts.front cuts.rear
    (F.allowed_slot D other 3 p ok.1) (F.allowed_slot D other 4 q ok.2.1)
    (F.allowed_slot D other 5 r ok.2.2)

end RKResearch.Certified.Graded.DepthEight
