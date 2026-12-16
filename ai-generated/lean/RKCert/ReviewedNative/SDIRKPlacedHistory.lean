module

public import RKCert.ReviewedNative.SDIRKProtectedHeadLift
public import RKCert.ReviewedNative.SDIRKReusableCohorts
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fintype.Sigma
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Placed cohorts persist under a real chronological append -/

namespace RKResearch.Certified.SDIRKReusableCohorts

open scoped Matrix BigOperators

variable {K : Type*} [Field K]

/-- A literal closed initial block of a chronological tableau. -/
structure CohortClosedPrefix {old extra : ℕ} (A : Matrix (Fin old) (Fin old) K)
    (A' : Matrix (Fin (old+extra)) (Fin (old+extra)) K) : Prop where
  same : ∀ i j : Fin old, A' (i.castAdd extra) (j.castAdd extra) = A i j
  closed : ∀ (i : Fin old) (j : Fin extra), A' (i.castAdd extra) (j.natAdd old) = 0

/-- The labels and clock values of one physical batch, together with
its actual old-tableau local order. -/
structure PlacedCohort {width : ℕ} (A : Matrix (Fin width) (Fin width) K)
    (Label : Type*) (grade : ℕ) where
  clock : Label → K
  rows : StageCohort A clock grade

/-- Under a closed append all clocks and local grades remain exactly
the same. Only the type of the original row index changes. -/
def PlacedCohort.on_prefix {old extra grade : ℕ} {σ : Type*}
    {A : Matrix (Fin old) (Fin old) K} {A' : Matrix (Fin (old+extra)) (Fin (old+extra)) K}
    (C : PlacedCohort A σ grade) (cl : CohortClosedPrefix A A') :
    PlacedCohort A' σ grade :=
  ⟨C.clock, C.rows.on_closedPrefix finSumFinEquiv cl.same cl.closed⟩

@[simp] theorem PlacedCohort.on_prefix_stage {old extra grade : ℕ} {σ : Type*}
    {A : Matrix (Fin old) (Fin old) K} {A' : Matrix (Fin (old+extra)) (Fin (old+extra)) K}
    (C : PlacedCohort A σ grade) (cl : CohortClosedPrefix A A') (i : σ) :
    (C.on_prefix cl).rows.stage i = (C.rows.stage i).castAdd extra := rfl

/-- Keep finitely many marked coordinates of a real cohort, without
creating any fresh row. -/
def PlacedCohort.restrict {width grade : ℕ} {σ τ : Type*}
    {A : Matrix (Fin width) (Fin width) K} (C : PlacedCohort A σ grade) (e : τ ↪ σ) :
    PlacedCohort A τ grade :=
  ⟨C.clock ∘ e, ⟨e.trans C.rows.stage, fun i => C.rows.clock_eq (e i),
    fun i => C.rows.pureAt (e i)⟩⟩

/-- The entry at a birth can have its own number of marked rows and
its own grade. Comparing their physical positions also certifies
disjointness between any two births, even if their clocks later collide. -/
structure PlacedHistory {width : ℕ} (A : Matrix (Fin width) (Fin width) K)
    (first next : ℕ) (marks grade : ℕ → ℕ) where
  birth : ∀ m, first ≤ m → m < next → PlacedCohort A (Fin (marks m)) (grade m)
  before : ∀ {m k} (fm : first≤m) (lm : m<next) (fk : first≤k) (lk : k<next), m<k →
    ∀ i j, ((birth m fm lm).rows.stage i).val < ((birth k fk lk).rows.stage j).val

namespace PlacedHistory

variable {old extra first next : ℕ} {marks grade : ℕ → ℕ}
    {A : Matrix (Fin old) (Fin old) K} {A' : Matrix (Fin (old+extra)) (Fin (old+extra)) K}

def singleton (C : PlacedCohort A (Fin (marks first)) (grade first)) :
    PlacedHistory A first (first+1) marks grade where
  birth m fm lm :=
    have eq : m=first := by omega
    eq.symm ▸ C
  before _ _ _ _ lt := by omega

/-- Attach the actual cohorts of one newest birth. The previous
rows keep their literal indices and clocks in the real new matrix.
The new cohort lives strictly after the previous width. -/
def append (H : PlacedHistory A first next marks grade) (cl : CohortClosedPrefix A A')
    (new : PlacedCohort A' (Fin (marks next)) (grade next))
    (fresh : ∀ i, old ≤ (new.rows.stage i).val) :
    PlacedHistory A' first (next+1) marks grade := by
  let entry (m : ℕ) (fm : first ≤ m) (lm : m < next+1) :
      PlacedCohort A' (Fin (marks m)) (grade m) :=
    if last : m<next then (H.birth m fm last).on_prefix cl
    else
      have eq : m=next := by omega
      eq.symm ▸ new
  have oldEntry (m : ℕ) (fm : first≤m) (lm : m<next+1) (hm : m<next) :
      entry m fm lm = (H.birth m fm hm).on_prefix cl := by
    unfold entry
    rw [dite_eq_left hm]
  have newEntry (fn : first≤next) (ln : next<next+1) : entry next fn ln = new := by
    unfold entry
    rw [dite_eq_right (lt_irrefl next)]
  refine ⟨entry, ?_⟩
  intro m k fm lm fk lk earlier i j
  have hm : m<next := by omega
  change ((entry m fm lm).rows.stage i).val < ((entry k fk lk).rows.stage j).val
  rw [oldEntry m fm lm hm, PlacedCohort.on_prefix_stage, Fin.val_castAdd]
  by_cases hk : k<next
  · rw [oldEntry k fk lk hk, PlacedCohort.on_prefix_stage, Fin.val_castAdd]
    exact H.before fm hm fk hk earlier i j
  · have eq : k=next := by omega
    subst k
    rw [newEntry fk lk]
    exact ((H.birth m fm hm).rows.stage i).isLt.trans_le (fresh j)

theorem append_birth_of_lt (H : PlacedHistory A first next marks grade)
    (cl : CohortClosedPrefix A A') (new : PlacedCohort A' (Fin (marks next)) (grade next))
    (fresh : ∀ i, old ≤ (new.rows.stage i).val) {m : ℕ} (fm : first≤m) (lm : m<next) :
    (H.append cl new fresh).birth m fm (by omega) = (H.birth m fm lm).on_prefix cl := by
  unfold append
  dsimp only
  rw [dite_eq_left lm]

theorem append_birth_last (H : PlacedHistory A first next marks grade)
    (cl : CohortClosedPrefix A A') (new : PlacedCohort A' (Fin (marks next)) (grade next))
    (fresh : ∀ i, old ≤ (new.rows.stage i).val) (fn : first≤next) :
    (H.append cl new fresh).birth next fn (by omega) = new := by
  unfold append
  dsimp only
  rw [dite_eq_right (lt_irrefl next)]

/-- Both the steady and jump lifts share this exact layout. The
protected fresh slot is unchanged by the chronological reversal
of the reflected pivots. -/
def append_protected {fresh high pivots : ℕ}
    {B : Matrix (Fin (old+(fresh+pivots))) (Fin (old+(fresh+pivots))) K}
    (H : PlacedHistory A first next marks grade) (cl : CohortClosedPrefix A B)
    (C : PlacedCohort B (Fin high) (grade next)) (take : Fin (marks next) ↪ Fin high)
    (slot : Fin high ↪ Fin fresh)
    (location : ∀ i, C.rows.stage i =
      protectedChronologicalEquiv old fresh pivots (Sum.inr (Sum.inl (slot i)))) :
    PlacedHistory B first (next+1) marks grade :=
  H.append cl (C.restrict take) (fun i => by
    change old ≤ (C.rows.stage (take i)).val
    rw [location]
    change old ≤ old + (slot (take i)).val
    omega)

/-- Label all physical rows in a finite inventory of past cohorts.
No Cartesian product with virtual or expired rows is needed. -/
abbrev Inventory (marks : ℕ → ℕ) (S : Finset ℕ) := Σ m : S, Fin (marks m.val)

/-- Take the row-disjoint actual inventory at any paid common local
grade. Its clocks are inherited, not re-solved. -/
def inventory (H : PlacedHistory A first next marks grade) (S : Finset ℕ)
    (valid : ∀ m∈S, first≤m ∧ m<next) {d : ℕ} (height : ∀ m∈S, d≤grade m) :
    PlacedCohort A (Inventory marks S) d := by
  let C (m : S) := H.birth m (valid m m.property).1 (valid m m.property).2
  refine ⟨fun i => (C i.1).clock i.2,
    ⟨⟨fun i => (C i.1).rows.stage i.2, ?_⟩, fun i => (C i.1).rows.clock_eq i.2, ?_⟩⟩
  · rintro ⟨m,i⟩ ⟨k,j⟩ same
    change (C m).rows.stage i = (C k).rows.stage j at same
    by_cases eq : (m : ℕ) = k
    · have heq : m=k := Subtype.ext eq
      subst k
      exact congrArg (Sigma.mk m) ((C m).rows.stage.injective same)
    · exfalso
      have le₁ := valid m m.property
      have le₂ := valid k k.property
      have eq' := congrArg Fin.val same
      rcases lt_or_gt_of_ne eq with lt | gt
      · exact (ne_of_lt (H.before le₁.1 le₁.2 le₂.1 le₂.2 lt i j)) eq'
      · exact (ne_of_gt (H.before le₂.1 le₂.2 le₁.1 le₁.2 gt j i)) eq'
  · exact fun i t h => (C i.1).rows.pureAt i.2 t (h.trans (height i.1 i.1.property))

/-- A physical selection of the required size exists in a paid
inventory. Selecting from it consumes no part of the old history. -/
theorem exists_selection (marks : ℕ → ℕ) (S : Finset ℕ) (demand : ℕ)
    (capacity : demand≤∑ m∈S, marks m) : Nonempty (Fin demand ↪ Inventory marks S) := by
  have card : demand ≤ Fintype.card (Inventory marks S) := by
    unfold Inventory
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Finset.sum_coe_sort]
    exact capacity
  exact ⟨(Fin.castLEEmb card).trans (Fintype.equivFin _).symm.toEmbedding⟩

end PlacedHistory
end RKResearch.Certified.SDIRKReusableCohorts
