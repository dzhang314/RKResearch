module
public import RKCert.ReviewedNative.StageRestriction
public import Mathlib.Data.Matrix.Block
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.SharedOriginCombination
open RKResearch
open scoped Matrix
variable {I R : Type*} [Fintype I] [DecidableEq I] [CommSemiring R]
variable (n : I→ℕ)

/-- One common initial stage; each other stage retains its branch label. -/
abbrev Stage := Option (Σ i : I, Fin (n i))

def embed (i : I) : Fin (n i+1) ↪ Stage n where
  toFun := Fin.cases none (fun j=>some ⟨i,j⟩)
  inj' := by
    intro a b h
    cases a using Fin.cases <;> cases b using Fin.cases <;> simp_all

def merged (D : ∀ i, Matrix (Fin (n i+1)) (Fin (n i+1)) R) :
    Matrix (Stage n) (Stage n) R :=
  fun a b => match a,b with
    | none,_ => 0
    | some ⟨i,j⟩,none => D i j.succ 0
    | some ⟨i,j⟩,some ⟨l,k⟩ =>
        if h:i=l then D i j.succ (h ▸ k).succ else 0

def weights (v : ∀ i, Fin (n i+1)→R) : Stage n→R
  | none => ∑ i, v i 0
  | some ⟨i,j⟩ => v i j.succ

theorem submatrix_embed (D : ∀ i, Matrix (Fin (n i+1)) (Fin (n i+1)) R)
    (hD : ∀ i j, D i 0 j=0) (i : I) :
    (merged n D).submatrix (embed n i) (embed n i)=D i := by
  ext a b
  cases a using Fin.cases <;> cases b using Fin.cases <;>
    simp [Matrix.submatrix_apply,embed,merged,hD]

theorem closed_embed (D : ∀ i, Matrix (Fin (n i+1)) (Fin (n i+1)) R)
    (i : I) (a : Fin (n i+1)) (b : Stage n)
    (hb : b∉ Set.range (embed n i)) :
    merged n D (embed n i a) b=0 := by
  cases a using Fin.cases with
  | zero => rfl
  | succ j =>
    cases b with
    | none => exact False.elim (hb ⟨0,rfl⟩)
    | some l =>
      rcases l with ⟨l,k⟩
      have hne : i≠l := by
        intro h
        subst l
        exact hb ⟨k.succ,rfl⟩
      simp [embed,merged,hne]

theorem Φ_embed (D : ∀ i, Matrix (Fin (n i+1)) (Fin (n i+1)) R)
    (hD : ∀ i j, D i 0 j=0) (i : I) (t : FiniteRootedTree) :
    Φ t (merged n D) ∘ embed n i = Φ t (D i) := by
  rw [← StageRestriction.Φ_principal (embed n i) (closed_embed n D i) t,
      submatrix_embed n D hD]

theorem elementary (D : ∀ i, Matrix (Fin (n i+1)) (Fin (n i+1)) R)
    (hD : ∀ i j, D i 0 j=0) (v : ∀ i, Fin (n i+1)→R) (t : FiniteRootedTree) :
    weights n v ⬝ᵥ Φ t (merged n D) = ∑ i, v i ⬝ᵥ Φ t (D i) := by
  simp only [dotProduct]
  rw [Fintype.sum_option, Fintype.sum_sigma]
  simp only [weights,Fin.sum_univ_succ]
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h (j : Fin (n i+1)) := congrFun (Φ_embed n D hD i t) j
  simp only [Function.comp_apply] at h
  rw [← h 0]
  simp only [embed]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [← h j.succ]
  rfl

theorem card : Fintype.card (Stage n)=1+∑ i,n i := by
  simp [Stage, Fintype.card_sigma, add_comm]

/-- A natural-number rank increasing along every possible nonzero tap.
The branches can therefore be interleaved in arbitrary within-rank order. -/
def rank : Stage n→ℕ
  | none => 0
  | some ⟨_,j⟩ => j.val+1

theorem strict_rank (D : ∀ i, Matrix (Fin (n i+1)) (Fin (n i+1)) R)
    (hD : ∀ i a b, a≤b→D i a b=0) (a b : Stage n)
    (h : rank n a≤rank n b) : merged n D a b=0 := by
  cases a with
  | none => rfl
  | some a =>
    rcases a with ⟨i,j⟩
    cases b with
    | none => simp [rank] at h
    | some b =>
      rcases b with ⟨l,k⟩
      by_cases he : i=l
      · subst l
        simp only [merged,dite_true]
        apply hD
        exact h
      · simp [merged,he]


noncomputable def score (a : Stage n) : ℕ :=
  Fintype.card (Stage n)*rank n a+(Fintype.equivFin (Stage n) a).val

theorem score_lt {a b : Stage n} (h : rank n a<rank n b) : score n a<score n b := by
  unfold score
  calc
    _ < Fintype.card (Stage n)*(rank n a+1) := by
      rw [Nat.mul_add,Nat.mul_one]
      exact Nat.add_lt_add_left (Fin.isLt _) _
    _ ≤ Fintype.card (Stage n)*rank n b := Nat.mul_le_mul_left _ h
    _ ≤ _ := Nat.le_add_right _ _

theorem score_injective : Function.Injective (score n) := by
  intro a b h
  have hr : rank n a=rank n b := by
    rcases lt_trichotomy (rank n a) (rank n b) with hl|he|hg
    · exact False.elim ((ne_of_lt (score_lt n hl)) h)
    · exact he
    · exact False.elim ((ne_of_lt (score_lt n hg)) h.symm)
  unfold score at h
  rw [hr] at h
  apply (Fintype.equivFin (Stage n)).injective
  exact Fin.ext (Nat.add_left_cancel h)

noncomputable def chronological : Fin (1+∑ i,n i) ≃ Stage n := by
  letI : LinearOrder (Stage n) := LinearOrder.lift' (score n) (score_injective n)
  exact (Fintype.orderIsoFinOfCardEq (Stage n) (card n)).toEquiv

theorem chronological_rank (a b : Fin (1+∑ i,n i)) (h : a≤b) :
    rank n (chronological n a)≤rank n (chronological n b) := by
  letI : LinearOrder (Stage n) := LinearOrder.lift' (score n) (score_injective n)
  have hs : score n (chronological n a)≤score n (chronological n b) :=
    (Fintype.orderIsoFinOfCardEq (Stage n) (card n)).monotone h
  exact le_of_not_gt (fun hlt=>(not_lt_of_ge hs) (score_lt n hlt))

/-- Reindex the common-origin construction by contiguous, chronological
stage numbers, preserving every elementary weight. -/
noncomputable def tableau (D : ∀ i, Matrix (Fin (n i+1)) (Fin (n i+1)) R) :
    Matrix (Fin (1+∑ i,n i)) (Fin (1+∑ i,n i)) R :=
  (merged n D).submatrix (chronological n) (chronological n)

noncomputable def output (v : ∀ i, Fin (n i+1)→R) : Fin (1+∑ i,n i)→R :=
  weights n v ∘ chronological n

theorem tableau_explicit (D : ∀ i, Matrix (Fin (n i+1)) (Fin (n i+1)) R)
    (hD : ∀ i a b, a≤b→D i a b=0) (a b : Fin (1+∑ i,n i)) (h : a≤b) :
    tableau n D a b=0 :=
  strict_rank n D hD _ _ (chronological_rank n a b h)

theorem tableau_elementary (D : ∀ i, Matrix (Fin (n i+1)) (Fin (n i+1)) R)
    (hD : ∀ i j, D i 0 j=0) (v : ∀ i, Fin (n i+1)→R) (t : FiniteRootedTree) :
    output n v ⬝ᵥ Φ t (tableau n D)=∑ i, v i ⬝ᵥ Φ t (D i) := by
  unfold tableau output
  have he := StageRestriction.scalar_principal (A:=merged n D) (chronological n).toEmbedding
    (fun _ j hj=>False.elim (hj ((chronological n).surjective j)))
    (weights n v) (fun j hj=>False.elim (hj ((chronological n).surjective j))) t
  exact he.trans (elementary n D hD v t)

end RKResearch.Certified.SharedOriginCombination
