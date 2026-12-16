module

public import RKCert.ReviewedNative.SDIRKPlacedHistory
import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

/-! # Youngest-suffix loans of actual protected rows

Roles and local grades come from a placed history. Given audited coverage and
capacity of a birth window, the loan plan picks its required youngest suffix,
without modifying any stage or identifying clocks of different rows.
-/

namespace RKResearch.Certified.SDIRKReusableCohorts.PlacedHistory

open scoped Matrix BigOperators

variable {K : Type*} [Field K]

/-- Number of eligible marks from birth `lo` through the birth before `hi`. -/
def loanOffset (marks : ℕ → ℕ) (lo hi : ℕ) : ℕ :=
  ∑ m ∈ Finset.Ico lo hi, marks m

private theorem offset_append (count : ℕ → ℕ) {a b c : ℕ}
    (ab : a ≤ b) (bc : b ≤ c) :
    loanOffset count a b + loanOffset count b c = loanOffset count a c := by
  exact Finset.sum_Ico_consecutive count ab bc

private theorem offset_succ (count : ℕ → ℕ) {a b : ℕ} (ab : a ≤ b) :
    loanOffset count a (b+1) = loanOffset count a b + count b := by
  exact Finset.sum_Ico_succ_top ab count

private theorem offset_mono (count : ℕ → ℕ) {a b c : ℕ}
    (ab : a ≤ b) (bc : b ≤ c) :
    loanOffset count a b ≤ loanOffset count a c := by
  rw [← offset_append count ab bc]
  exact Nat.le_add_right _ _

/-- Number the actual eligible marks by birth, then by their label within
that birth. Local label order need not be physical row order. -/
private def windowRank (count : ℕ → ℕ) (lo hi : ℕ) :
    Inventory count (Finset.Ico lo hi) → Fin (loanOffset count lo hi) :=
  fun i =>
    have mem := Finset.mem_Ico.mp i.1.property
    ⟨loanOffset count lo i.1.val + i.2.val, by
      calc
        _ < loanOffset count lo i.1.val + count i.1.val :=
          Nat.add_lt_add_left i.2.isLt _
        _ = loanOffset count lo (i.1.val+1) := (offset_succ count mem.1).symm
        _ ≤ _ := offset_mono count (mem.1.trans (Nat.le_succ _))
          (Nat.succ_le_of_lt mem.2)⟩

private theorem windowRank_bijective (count : ℕ → ℕ) (lo hi : ℕ) :
    Function.Bijective (windowRank count lo hi) := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  constructor
  · rintro ⟨m,i⟩ ⟨n,j⟩ eq
    have ordEq := congrArg Fin.val eq
    change loanOffset count lo m.val + i.val = loanOffset count lo n.val + j.val at ordEq
    have separate {a b : Finset.Ico lo hi} (hab : a.val < b.val)
        (x : Fin (count a.val)) (y : Fin (count b.val)) :
        loanOffset count lo a.val + x.val < loanOffset count lo b.val + y.val := by
      have ha := (Finset.mem_Ico.mp a.property).1
      have hstep := offset_mono count (ha.trans (Nat.le_succ _)) (Nat.succ_le_of_lt hab)
      rw [offset_succ count ha] at hstep
      have local_lt := x.isLt
      omega
    have same : m = n := Subtype.ext (by
      by_contra ne
      rcases lt_or_gt_of_ne ne with less | greater
      · exact (ne_of_lt (separate less i j)) ordEq
      · exact (ne_of_gt (separate greater j i)) ordEq)
    subst n
    exact congrArg (Sigma.mk m) (Fin.ext (by omega))
  · rw [Fintype.card_fin]
    unfold Inventory loanOffset
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Finset.sum_coe_sort]

variable {width first next : ℕ} {marks height : ℕ → ℕ}
    {A : Matrix (Fin width) (Fin width) K}

/-- Keep one explicitly assigned role of every birth. Stage placement, local
grade and the role's original clock values are inherited without a new solve. -/
def restrict_marks (H : PlacedHistory A first next marks height) (count : ℕ → ℕ)
    (slot : ∀ m, Fin (count m) ↪ Fin (marks m)) :
    PlacedHistory A first next count height where
  birth m hm hnext := (H.birth m hm hnext).restrict (slot m)
  before hm hnext hk knext order i j :=
    H.before hm hnext hk knext order (slot _ i) (slot _ j)

/-- A nonconsuming selection from one eligible birth window. `ordinal`
certifies the youngest suffix in the order of the whole eligible history,
and `owned` identifies each selection's original birth clock and stage. -/
structure YoungestLoans (H : PlacedHistory A first next marks height)
    (cut demand d : ℕ) (starts : first ≤ cut) where
  pick : Fin demand ↪ Inventory marks (Finset.Ico cut next)
  actual : PlacedCohort A (Fin demand) d
  ordinal : ∀ i,
    loanOffset marks first (pick i).1.val + (pick i).2.val =
      loanOffset marks first next - demand + i.val
  owned : ∀ i,
    let m := (pick i).1
    let j := (pick i).2
    let C := H.birth m.val (starts.trans (Finset.mem_Ico.mp m.property).1)
          (Finset.mem_Ico.mp m.property).2
    actual.clock i = C.clock j ∧ actual.rows.stage i = C.rows.stage j

/-- Given actual coverage of a common local grade and enough eligible role
marks in the audited window, borrow its youngest marks. The tableau and
all clock assignments are unchanged. Distinct clock values, when needed,
are a separate obligation from these distinct physical rows. -/
theorem exists_youngest_loans (H : PlacedHistory A first next marks height)
    {cut demand d : ℕ} (starts : first ≤ cut) (ends : cut ≤ next)
    (covered : ∀ m ∈ Finset.Ico cut next, d ≤ height m)
    (capacity : demand ≤ loanOffset marks cut next) :
    Nonempty (YoungestLoans H cut demand d starts) := by
  let rank := Equiv.ofBijective (windowRank marks cut next)
    (windowRank_bijective marks cut next)
  let suffix : Fin demand ↪ Fin (loanOffset marks cut next) :=
    ⟨fun i => ⟨loanOffset marks cut next - demand + i.val, by
      have bound := i.isLt
      omega⟩, fun x y eq => Fin.ext (by
      have eq' := congrArg Fin.val eq
      change loanOffset marks cut next - demand + x.val =
        loanOffset marks cut next - demand + y.val at eq'
      omega)⟩
  let pick := suffix.trans rank.symm.toEmbedding
  have valid : ∀ m ∈ Finset.Ico cut next, first ≤ m ∧ m < next := fun m mem =>
    ⟨starts.trans (Finset.mem_Ico.mp mem).1, (Finset.mem_Ico.mp mem).2⟩
  refine ⟨⟨pick, (H.inventory _ valid covered).restrict pick, ?_, ?_⟩⟩
  · intro i
    have rankEq : rank (pick i) = suffix i := rank.apply_symm_apply (suffix i)
    have localEq := congrArg Fin.val rankEq
    change loanOffset marks cut (pick i).1.val + (pick i).2.val =
      loanOffset marks cut next - demand + i.val at localEq
    have mid := offset_append marks starts (Finset.mem_Ico.mp (pick i).1.property).1
    have total := offset_append marks starts ends
    omega
  · intro i
    exact ⟨rfl, rfl⟩

end RKResearch.Certified.SDIRKReusableCohorts.PlacedHistory
