module
public import RKCert.ReviewedNative.Chronological.DualWindowPath
import Mathlib.Tactic.NoncommRing

@[expose] public section
namespace RKResearch.Certified.Graded.Chronological
open Module Matrix
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] {n : ℕ}

def cellDiagonal (cell : Fin n→ℕ) (M : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  fun i j=>if cell i=cell j then M i j else 0

def CellLower (cell : Fin n→ℕ) (M : Matrix (Fin n) (Fin n) K) : Prop :=
  ∀ i j,cell i < cell j→M i j=0

theorem cellLower_of_lower (cell : Fin n→ℕ) (hc : Monotone cell)
    (M : Matrix (Fin n) (Fin n) K) (hM : M.IsLowerTriangular) : CellLower cell M := by
  intro i j h
  apply hM
  by_contra hn
  exact (not_le_of_gt h) (hc (le_of_not_gt hn))

theorem cellDiagonal_nonzero (cell : Fin n→ℕ) (M : Matrix (Fin n) (Fin n) K) (i j : Fin n)
    (h : cellDiagonal cell M i j≠0) : cell i=cell j ∧ M i j≠0 := by
  by_cases he : cell i=cell j
  · exact ⟨he,by simpa [cellDiagonal,he] using h⟩
  · exact False.elim (h (by simp [cellDiagonal,he]))

theorem cellOff_nonzero (cell : Fin n→ℕ) (M : Matrix (Fin n) (Fin n) K)
    (hM : CellLower cell M) (i j : Fin n) (h : (M-cellDiagonal cell M) i j≠0) :
    cell j < cell i ∧ M i j≠0 := by
  have hne : cell i≠cell j := by
    intro he
    exact h (by simp [cellDiagonal,he])
  have hn : M i j≠0 := by simpa [cellDiagonal,hne] using h
  exact ⟨lt_of_le_of_ne (le_of_not_gt (fun he=>hn (hM i j he))) hne.symm,hn⟩

theorem cellDiagonal_mul (cell : Fin n→ℕ) (A B : Matrix (Fin n) (Fin n) K)
    (hA : CellLower cell A) (hB : CellLower cell B) :
    cellDiagonal cell (A*B)=cellDiagonal cell A*cellDiagonal cell B := by
  ext i j
  simp only [cellDiagonal,Matrix.mul_apply]
  by_cases he : cell i=cell j
  · rw [if_pos he]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : cell i=cell k
    · rw [if_pos hk,if_pos (hk.symm.trans he)]
    · rw [if_neg hk,zero_mul]
      rcases lt_or_gt_of_ne hk with h|h
      · rw [hA _ _ h,zero_mul]
      · rw [hB _ _ (h.trans_eq he),mul_zero]
  · rw [if_neg he]
    symm
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : cell i=cell k
    · rw [if_pos hk,if_neg (fun h=>he (hk.trans h)),mul_zero]
    · rw [if_neg hk,zero_mul]

theorem cellDiagonal_one (cell : Fin n→ℕ) : cellDiagonal cell (1 : Matrix (Fin n) (Fin n) K)=1 := by
  ext i j
  by_cases h : i=j
  · subst j; simp [cellDiagonal]
  · simp [cellDiagonal,Matrix.one_apply_ne h]

theorem matrix_mul_nonzero_factor (A B : Matrix (Fin n) (Fin n) K) (i j : Fin n)
    (h : (A*B) i j≠0) : ∃ k,A i k≠0 ∧ B k j≠0 := by
  by_contra hn
  apply h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases he : A i k=0
  · rw [he,zero_mul]
  · have he' : B k j=0 := by
      by_contra hh
      exact hn ⟨k,he,hh⟩
    rw [he',mul_zero]

/-- A block-diagonal prefix is kept as a whole. Induction on the
remaining path either extends this prefix or crosses a cell exactly
once, so there is only one cell fee per visit. This replaces an
explicit expansion over all possible crossing positions. -/
theorem multicell_prefix_join
    (cell : Fin n→ℕ) (label : WindowState→Fin n→ℕ) (fee : ℕ)
    (M : ∀ {s t : WindowState},WindowPath s t→Matrix (Fin n) (Fin n) K)
    (aM : ∀ {s t : WindowState},WindowArrow s t→Matrix (Fin n) (Fin n) K)
    (hNil : ∀ s,M (.nil s)=1)
    (hCons : ∀ {s t u} (a : WindowArrow s t) (p : WindowPath t u),M (.cons a p)=M p*aM a)
    (hAppend : ∀ {s t u} (p : WindowPath s t) (q : WindowPath t u),M (p.append q)=M q*M p)
    (hLower : ∀ {s t} (p : WindowPath s t),CellLower cell (M p))
    (hArrowLower : ∀ {s t} (a : WindowArrow s t),CellLower cell (aM a))
    (hArrow : ∀ {s t} (a : WindowArrow s t) i j,aM a i j≠0→label t i ≤ label s j+2)
    (hCell : ∀ {s t} (p : WindowPath s t) i j,cell i=cell j→M p i j≠0→
      label t i ≤ label s j+p.cost+fee)
    {t u : WindowState} (p : WindowPath t u) :
    ∀ {s} (q : WindowPath s t) i j,(M p*cellDiagonal cell (M q)) i j≠0 →
      cell j ≤ cell i ∧
      label u i ≤ label s j+p.cost+q.cost+fee*(cell i-cell j+1)+2*(cell i-cell j) := by
  induction p with
  | nil t =>
    intro s q i j hn
    rw [hNil,Matrix.one_mul] at hn
    obtain ⟨hc,hm⟩ := cellDiagonal_nonzero cell (M q) i j hn
    refine ⟨hc.ge,?_⟩
    have h := hCell q i j hc hm
    simpa [hc,WindowPath.cost] using h
  | @cons s0 t0 u0 a p ih =>
    intro s q i j hn
    rw [hCons] at hn
    have he : (M p*aM a)*cellDiagonal cell (M q)=
        M p*(cellDiagonal cell (aM a)*cellDiagonal cell (M q))+
        M p*(aM a-cellDiagonal cell (aM a))*cellDiagonal cell (M q) := by
      noncomm_ring
    rw [he,Matrix.add_apply] at hn
    by_cases hstay : (M p*(cellDiagonal cell (aM a)*cellDiagonal cell (M q))) i j≠0
    · let q' := q.append (.cons a (.nil _))
      have hM : M q'=aM a*M q := by rw [hAppend,hCons,hNil,Matrix.one_mul]
      rw [← cellDiagonal_mul cell _ _ (hArrowLower a) (hLower q),← hM] at hstay
      have h := ih q' i j hstay
      have hcost : q'.cost=q.cost+a.cost := by simp [q',WindowPath.append_cost,WindowPath.cost]
      refine ⟨h.1,?_⟩
      rw [hcost] at h
      simp only [WindowPath.cost]
      omega
    · have hoff : (M p*(aM a-cellDiagonal cell (aM a))*cellDiagonal cell (M q)) i j≠0 := by
        have hzero := not_ne_iff.mp hstay
        rwa [hzero,zero_add] at hn
      obtain ⟨l,hl,hlq⟩ := matrix_mul_nonzero_factor _ _ i j hoff
      obtain ⟨hc,hq⟩ := cellDiagonal_nonzero cell (M q) l j hlq
      obtain ⟨k,hpk,hka⟩ := matrix_mul_nonzero_factor _ _ i l hl
      obtain ⟨hcross,ha⟩ := cellOff_nonzero cell (aM a) (hArrowLower a) k l hka
      have hp0 : (M p*cellDiagonal cell (M (.nil t0))) i k≠0 := by
        rw [hNil,cellDiagonal_one,Matrix.mul_one]
        exact hpk
      obtain ⟨hki,hlabel⟩ := ih (.nil t0) i k hp0
      have hloc := hCell q l j hc hq
      have har := hArrow a k l ha
      have hjk : cell j < cell k := by rw [← hc]; exact hcross
      have hdist : cell i-cell k+1 ≤ cell i-cell j := by omega
      have hfee := Nat.mul_le_mul_left fee hdist
      simp only [WindowPath.cost] at hlabel ⊢
      refine ⟨by omega,?_⟩
      have hfee' : fee*(cell i-cell j+1)=fee*(cell i-cell j)+fee := by rw [Nat.mul_add,Nat.mul_one]
      omega

theorem multicell_join
    (cell : Fin n→ℕ) (label : WindowState→Fin n→ℕ) (fee : ℕ)
    (M : ∀ {s t : WindowState},WindowPath s t→Matrix (Fin n) (Fin n) K)
    (aM : ∀ {s t : WindowState},WindowArrow s t→Matrix (Fin n) (Fin n) K)
    (hNil : ∀ s,M (.nil s)=1)
    (hCons : ∀ {s t u} (a : WindowArrow s t) (p : WindowPath t u),M (.cons a p)=M p*aM a)
    (hAppend : ∀ {s t u} (p : WindowPath s t) (q : WindowPath t u),M (p.append q)=M q*M p)
    (hLower : ∀ {s t} (p : WindowPath s t),CellLower cell (M p))
    (hArrowLower : ∀ {s t} (a : WindowArrow s t),CellLower cell (aM a))
    (hArrow : ∀ {s t} (a : WindowArrow s t) i j,aM a i j≠0→label t i ≤ label s j+2)
    (hCell : ∀ {s t} (p : WindowPath s t) i j,cell i=cell j→M p i j≠0→
      label t i ≤ label s j+p.cost+fee)
    {s t : WindowState} (p : WindowPath s t) (i j : Fin n) (h : M p i j≠0) :
    cell j ≤ cell i ∧ label t i ≤ label s j+p.cost+fee*(cell i-cell j+1)+2*(cell i-cell j) := by
  have h' := multicell_prefix_join cell label fee M aM hNil hCons hAppend hLower hArrowLower hArrow hCell p
    (.nil s) i j (by rw [hNil,cellDiagonal_one,Matrix.mul_one]; exact h)
  simpa [WindowPath.cost] using h'

end
end RKResearch.Certified.Graded.Chronological
