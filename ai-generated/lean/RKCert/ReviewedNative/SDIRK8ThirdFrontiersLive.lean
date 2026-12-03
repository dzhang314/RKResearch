module

public import RKCert.ReviewedNative.SDIRK8OneEndedNoLoss

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.LostHead
open GradedPathHeight ShiftedWords Accelerated RearRead
variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

/-- A fixed ordinary height cover with a singleton prefix has an
actual nonzero head coordinate at height three. The opposite end
of the cover need not have a singleton prefix. -/
theorem live_front (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀k,A k k=g) {m : Fin 9} (l : 3≤m.val)
    (D : Profile (edgeMatrix A g) b 8) (other : ∀j : Fin 9,j≠m → D.Alone j.val (F.spine.node j)) :
    ∃i,D.active i ∧ D.level i=3 ∧ high A g F.leftShift i≠0 := by
  cases s with
  | zero=>have bad:=F.width;omega
  | succ n=>
    have alone (r : Fin 9) (h : r.val<3) := other r (by intro eq;subst r;omega)
    have arr (r : Fin 9) : Arrives (edgeMatrix A g) r.val (F.spine.node r):=by
      rw [←F.spine.front r]
      exact incoming_attained 8 _
    have mc:=high_support o F.width.le lo g ng hd D (alone 0 (by decide)) (alone 1 (by decide))
      (alone 2 (by decide)) (arr 1) (arr 2)
    change D.Col 3 (high A g F.leftShift) at mc
    by_contra h
    apply (every_cover F o ng D F.leftShift).1
    intro i ai hi
    have lower:=mc i ai hi
    by_contra lt
    exact h ⟨i,ai,by omega,hi⟩

/-- In the reflected direction the input really is b. A nonzero
coordinate at original level five is earned even with silent weights. -/
theorem live_rear (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀k,A k k=g) {m : Fin 9} (l : m.val≤5)
    (D : Profile (edgeMatrix A g) b 8) (other : ∀j : Fin 9,j≠m → D.Alone j.val (F.spine.node j)) :
    ∃i,D.active i ∧ D.level i=5 ∧ low A b g F.rightShift i≠0 := by
  have alone (r : Fin 9) (h : 5<r.val) := other r (by intro eq;subst r;omega)
  have steps : Steps (edgeMatrix A g) b (8-(6:Fin 9).val) (F.spine.node 6):=by
    rw [←F.spine.rear 6]
    exact outgoing_attained F.noNine (F.live _)
  have mc:=low_support (H:=5) o F.width.le lo ng hd D (alone 8 (by decide)) (alone 7 (by decide))
    (alone 6 (by decide)) steps
  change D.Row 5 (low A b g F.rightShift) at mc
  by_contra h
  apply (every_cover F o ng D F.rightShift).2
  intro i hi
  obtain ⟨ai,upper⟩:=mc i hi
  refine ⟨ai,?_⟩
  by_contra lt
  exact h ⟨i,ai,by omega,hi⟩

/-- At the fixed central placement the two actual original singleton
coordinates are nonzero separately; nothing yet asserts that two
distinct products across the middle doubleton do not cancel. -/
theorem central_live (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀k,A k k=g) (D : Profile (edgeMatrix A g) b 8) (at4 : D.level F.extra=4) :
    high A g F.leftShift (F.spine.node 3)≠0 ∧ low A b g F.rightShift (F.spine.node 5)≠0 := by
  obtain ⟨m,me,_,other⟩:=F.fibres D
  have m4 : m=(4:Fin 9):=Fin.ext (me.symm.trans at4)
  subst m
  obtain ⟨i,ai,li,hi⟩:=live_front F o lo ng hd (by decide) D other
  obtain ⟨j,aj,lj,hj⟩:=live_rear F o lo ng hd (by decide) D other
  rw [(other 3 (by decide)).2.2 i ai li] at hi
  rw [(other 5 (by decide)).2.2 j aj lj] at hj
  exact ⟨hi,hj⟩

end RKResearch.Certified.Graded.DepthEight.LostHead
