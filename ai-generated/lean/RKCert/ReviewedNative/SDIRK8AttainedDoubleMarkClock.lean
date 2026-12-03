module

public import RKCert.ReviewedNative.GradedCenteredReadInsertion
public import RKCert.ReviewedNative.SDIRK8CentralOriginalNoncancellation

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.CenteredRead
open GradedPathHeight ShiftedWords CentralPower

inductive Placement
  | early | central | late
  deriving DecidableEq

def Placement.level : Placement→Fin 9
  | .early=>3
  | .central=>4
  | .late=>5

def Placement.first : Placement→Fin 9
  | .early=>4
  | .central | .late=>3

def Placement.last : Placement→Fin 9
  | .early | .central=>5
  | .late=>4

variable {K : Type*} [Field K]
def Placement.window (g : K) : Placement→Window K
  | .early=>⟨[.hop g],[],[]⟩
  | .central=>⟨[],[.hop g],[]⟩
  | .late=>⟨[],[],[.hop g]⟩

theorem Placement.same_denom (j : Placement) (g t u : K) :
    (j.window g).denom g t u=Accelerated.trace g t u (strictN g 2) := by
  cases j <;> rfl

variable {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

def Anchored (F : Frame A b g) (j : Placement) :=
  (j.window g).Paid g F.leftShift F.rightShift
    (nodes A (F.spine.node j.first)) (nodes A (F.spine.node j.last))

/-- The four true three-slot words give both literal singleton clock
slopes and a division-free clock elimination, in each placement. -/
theorem actual_marks [CharZero K] (F : Frame A b g) (j : Placement)
    (z : F.MiddleReads j.level) : Anchored F j := by
  cases j with
  | early=>
    refine Window.clear _ _ _ _ _ _ rfl ?_ ?_ ?_
    · exact z.zeros false true false (by unfold Permitted Placement.level;decide)
    · exact z.zeros false false true (by unfold Permitted Placement.level;decide)
    · exact z.zeros false true true (by unfold Permitted Placement.level;decide)
  | central=>
    refine Window.clear _ _ _ _ _ _ rfl ?_ ?_ ?_
    · exact z.zeros true false false (by unfold Permitted Placement.level;decide)
    · exact z.zeros false false true (by unfold Permitted Placement.level;decide)
    · exact z.zeros true false true (by unfold Permitted Placement.level;decide)
  | late=>
    refine Window.clear _ _ _ _ _ _ rfl ?_ ?_ ?_
    · exact z.zeros true false false (by unfold Permitted Placement.level;decide)
    · exact z.zeros false true false (by unfold Permitted Placement.level;decide)
    · exact z.zeros true true false (by unfold Permitted Placement.level;decide)

variable [CharZero K]

theorem attainable_marks (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀ i,A i i=g) (j : Placement)
    (l : F.incoming≤j.level.val) (r : j.level.val+F.outgoing≤8) : Anchored F j := by
  have m : 3≤j.level.val ∧ j.level.val≤5:=by cases j <;> decide
  exact actual_marks F j (F.every_middle o lo ng hd j.level m.1 m.2 l r)

/-- The true ordinary clocks at the two singleton cut levels 3 and 5
are recovered from the scalar word ratios, without assuming anything
about the two separate interior clocks or their output weights. -/
theorem central_clocks (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀ i,A i i=g) (D : Profile (edgeMatrix A g) b 8) (at4 : D.level F.extra=4) :
    let W:=Placement.central.window g
    let d:=W.denom g F.leftShift F.rightShift
    d≠0 ∧ nodes A (F.spine.node 3)=W.front g F.leftShift F.rightShift/d ∧
      nodes A (F.spine.node 5)=W.rear g F.leftShift F.rightShift/d ∧ W.gate g F.leftShift F.rightShift=0 := by
  obtain ⟨k,level,_,other⟩:=F.fibres D
  have e : k=(4:Fin 9):=Fin.ext (level.symm.trans at4)
  subst k
  have bnd:=F.end_controls o lo ng hd (by decide) (by decide) D other
  have reads : F.MiddleReads 4:=⟨⟨bnd.left_live,bnd.right_live,bnd.next_mass⟩,
    ⟨bnd.left_second,bnd.right_second⟩,F.middle_word_zero o lo ng hd (by decide) (by decide) D other⟩
  have gates:=actual_marks F .central reads
  have nz:= (CentralSecant.central_noncancellation F o lo ng hd D at4).2.1
  rw [←Placement.same_denom .central] at nz
  exact ⟨nz,(eq_div_iff nz).2 gates.one.symm,(eq_div_iff nz).2 gates.two.symm,gates.joint⟩

end RKResearch.Certified.Graded.DepthEight.CenteredRead
