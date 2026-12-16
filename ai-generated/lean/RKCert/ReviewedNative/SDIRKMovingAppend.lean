module

public import RKCert.ReviewedNative.SDIRKMovingCopyPlan
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # A real moving append preserves all of the old physical state -/

namespace RKResearch.Certified.SDIRKReusableCohorts

open NewtonTail
open scoped Matrix

variable {K : Type*} [Field K] {P m old extra : ℕ}

/-- A next tableau carrying its complete moving state and exact
coordinate-preserving relation to the old tableau. The output
weights may change, but no old physical row or clock moves. -/
structure MovingAppend (S : MovingState K P m old) (extra : ℕ) where
  after : MovingState K P (m+1) (old+extra)
  closed : CohortClosedPrefix S.A after.A
  retained : ∀ u (fu : 99≤u) (lu : u<m+1),
    let C := S.placed.birth u fu lu
    let C' := after.placed.birth u fu (by omega)
    (C'.clock = C.clock) ∧ ∀ i, C'.rows.stage i = (C.rows.stage i).castAdd extra

/-- A protected chronological fold, of either depth, updates the
physical state at the exact appended indices. Only the new cohort's
clocks need new distinctness, pin avoidance and bank receipts. -/
def MovingState.protectedAppend {fresh high pivots : ℕ}
    (S : MovingState K P m old)
    {A : Matrix (Fin (old+(fresh+pivots))) (Fin (old+(fresh+pivots))) K}
    (b : Fin (old+(fresh+pivots)) → K) (lower : A.IsLowerTriangular) (diag : ∀ i, A i i=1)
    (order : HasOrder (2*(m+1)+1) A b) (cl : CohortClosedPrefix S.A A)
    (born : PlacedCohort A (Fin high) (movingGrade (m+1)))
    (take : Fin (movingMarks (m+1)) ↪ Fin high) (slot : Fin high ↪ Fin fresh)
    (loc : ∀ i, born.rows.stage i =
      protectedChronologicalEquiv old fresh pivots (Sum.inr (Sum.inl (slot i))))
    (distinct : Function.Injective (born.clock ∘ take))
    (freshOld : ∀ i : MovingLiveLabels (m+1), ∀ j, S.liveCohort.clock i ≠ born.clock (take j))
    (freshPins : ∀ i (j : Fin (P/2)), born.clock (take i) ≠ reflectedSite 1 j)
    (bank : NextCohortBanks (born.clock ∘ take) (m+1) (movingDepth (m+1))) :
    MovingAppend S (fresh+pivots) := by
  let n := m+1
  let placed := S.placed.append_protected cl born take slot loc
  have oldBirth (u : ℕ) (fu : 99≤u) (lu : u<n) :
      placed.birth u fu (by omega) = (S.placed.birth u fu lu).on_prefix cl := by
    unfold placed PlacedHistory.append_protected
    exact PlacedHistory.append_birth_of_lt _ _ _ _ fu lu
  have newBirth (fn : 99≤n) :
      placed.birth n fn (Nat.lt_succ_self n) = born.restrict take := by
    unfold placed PlacedHistory.append_protected
    exact PlacedHistory.append_birth_last _ _ _ _ fn
  have start : 99≤n := S.first.trans (Nat.le_succ _)
  let T : MovingState K P n (old+(fresh+pivots)) :=
    ⟨A,b,lower,diag,order,start,placed,?_,?_,?_,?_⟩
  · exact ⟨T,cl,fun u fu lu => by
      change (placed.birth u fu (by omega)).clock = (S.placed.birth u fu lu).clock ∧ _
      rw [oldBirth u fu lu]
      exact ⟨rfl,fun _ => rfl⟩⟩
  · intro u fu lu
    by_cases earlier : u<n
    · rw [oldBirth u fu earlier]
      exact S.distinct u fu earlier
    · have eq : u=n := by omega
      subst u
      rw [newBirth]
      exact distinct
  · intro u v fu lu fv lv earlier alive i j
    have beforeNow : u<n := by omega
    rw [oldBirth u fu beforeNow]
    by_cases earlierV : v<n
    · rw [oldBirth v fv earlierV]
      exact S.separated u v fu beforeNow fv earlierV earlier alive i j
    · have eq : v=n := by omega
      subst v
      rw [newBirth]
      have live : u∈eligibleCohorts movingDepth 99 n :=
        mem_eligibleCohorts.mpr ⟨fu,beforeNow,alive⟩
      exact freshOld ⟨⟨u,live⟩,i⟩ j
  · intro u fu lu i j
    by_cases earlier : u<n
    · rw [oldBirth u fu earlier]
      exact S.pins u fu earlier i j
    · have eq : u=n := by omega
      subst u
      rw [newBirth]
      exact freshPins i j
  · rw [newBirth]
    exact bank

end RKResearch.Certified.SDIRKReusableCohorts
