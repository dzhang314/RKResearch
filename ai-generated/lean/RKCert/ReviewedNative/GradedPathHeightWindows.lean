module

public import RKCert.ReviewedNative.GradedPathHeightProfile
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-! Filters for arbitrary genuine rows and columns and exact contraction
across two singleton levels. The middle coefficient is the *entire*
matrix-power entry; distinct path products are permitted to cancel. -/
namespace RKResearch.Certified.GradedPathHeight.Profile
open scoped Matrix BigOperators

variable {I R : Type*}
section Filters
variable [Zero R] {N : Matrix I I R} {b : I → R} {H : ℕ} (D : Profile N b H)

def Col (a : ℕ) (x : I→R) : Prop := ∀ i,D.active i → x i≠0 → a≤D.level i
def Row (c : ℕ) (w : I→R) : Prop := ∀ i,w i≠0 → D.active i ∧ D.level i≤c
def Alone (k : ℕ) (j : I) : Prop := D.active j ∧ D.level j=k ∧
  ∀ i,D.active i → D.level i=k → i=j

theorem all_col (x : I→R) : D.Col 0 x := fun _ _ _=>Nat.zero_le _
theorem true_row : D.Row H b := fun i h=>⟨D.output i h,D.bound i (D.output i h)⟩
end Filters

section Products
variable [Semiring R] {N : Matrix I I R} {b : I → R} {H : ℕ} (D : Profile N b H)

theorem mark_col {a : ℕ} {x c : I→R} (hx : D.Col a x)
    (hc : ∀ i,D.active i → D.level i=a → c i=0) :
    D.Col (a+1) (fun i=>c i*x i) := by
  intro i hi nz
  change c i*x i≠0 at nz
  have xnz : x i≠0 := fun z=>nz (by rw [z,mul_zero])
  have atLeast := hx i hi xnz
  by_contra! low
  exact nz (by rw [hc i hi (by omega),zero_mul])

theorem mark_row {a : ℕ} {w c : I→R} (hw : D.Row (a+1) w)
    (hc : ∀ i,D.active i → D.level i=a+1 → c i=0) :
    D.Row a (fun i=>w i*c i) := by
  intro i nz
  change w i*c i≠0 at nz
  have wnz : w i≠0 := fun z=>nz (by rw [z,zero_mul])
  obtain ⟨hi,lim⟩ := hw i wnz
  refine ⟨hi,?_⟩
  by_contra! bad
  exact nz (by rw [hc i hi (by omega),mul_zero])

end Products

section Powers
variable [Fintype I] [DecidableEq I] [Semiring R] {N : Matrix I I R} {b : I → R} {H : ℕ}
variable (D : Profile N b H)

/-- A nonzero power entry requires a path. Only this direction is valid. -/
theorem power_support : ∀ {n : ℕ} {i j : I},D.active i → (N^n) i j≠0 →
    D.active j ∧ D.level j+n≤D.level i := by
  intro n
  induction n with
  | zero =>
    intro i j hi nz
    by_cases eq : i=j
    · subst j
      exact ⟨hi,by omega⟩
    · exact (nz (by simp [eq])).elim
  | succ n ih =>
    intro i j hi nz
    rw [pow_succ',Matrix.mul_apply] at nz
    obtain ⟨k,_,live⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
    have tap : N i k≠0 := fun z=>live (by rw [z,zero_mul])
    have tail : (N^n) k j≠0 := fun z=>live (by rw [z,mul_zero])
    obtain ⟨hk,inc⟩ := D.raises i k hi tap
    obtain ⟨hj,earlier⟩ := ih hk tail
    exact ⟨hj,by omega⟩

theorem col_power {a : ℕ} {x : I→R} (hx : D.Col a x) (n : ℕ) : D.Col (a+n) (N^n *ᵥ x) := by
  intro i hi nz
  change (∑ j,(N^n) i j*x j)≠0 at nz
  obtain ⟨j,_,live⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
  have et : (N^n) i j≠0 := fun z=>live (by rw [z,zero_mul])
  have ex : x j≠0 := fun z=>live (by rw [z,mul_zero])
  obtain ⟨hj,inc⟩ := D.power_support hi et
  have lo := hx j hj ex
  omega

theorem row_power {c n : ℕ} {w : I→R} (hw : D.Row (c+n) w) : D.Row c (w ᵥ* N^n) := by
  intro j nz
  change (∑ i,w i*(N^n) i j)≠0 at nz
  obtain ⟨i,_,live⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
  have ew : w i≠0 := fun z=>live (by rw [z,zero_mul])
  have et : (N^n) i j≠0 := fun z=>live (by rw [z,mul_zero])
  obtain ⟨hi,upper⟩ := hw i ew
  obtain ⟨hj,inc⟩ := D.power_support hi et
  exact ⟨hj,by omega⟩

omit [DecidableEq I] in
theorem singleton_dot {k : ℕ} {w x : I→R} {j : I}
    (unique : D.Alone k j) (hw : D.Row k w) (hx : D.Col k x) :
    w ⬝ᵥ x=w j*x j := by
  classical
  apply Finset.sum_eq_single j
  · intro i _ other
    by_contra nz
    have ew : w i≠0 := fun z=>nz (by rw [z,zero_mul])
    have ex : x i≠0 := fun z=>nz (by rw [z,mul_zero])
    obtain ⟨hi,up⟩ := hw i ew
    exact other (unique.2.2 i hi (le_antisymm up (hx i hi ex)))
  · simp

theorem singleton_value {a c n : ℕ} {x : I→R} {left right : I}
    (span : a+n=c) (first : D.Alone a left) (last : D.Alone c right) (hx : D.Col a x) :
    (N^n *ᵥ x) right=(N^n) right left*x left := by
  classical
  change (∑ j,(N^n) right j*x j)=_
  apply Finset.sum_eq_single left
  · intro j _ other
    by_contra nz
    have et : (N^n) right j≠0 := fun z=>nz (by rw [z,zero_mul])
    have ex : x j≠0 := fun z=>nz (by rw [z,mul_zero])
    obtain ⟨hj,hit⟩ := D.power_support last.1 et
    have lo := hx j hj ex
    have lc := last.2.1
    exact other (first.2.2 j hj (by omega))
  · simp

theorem two_cut {a c n : ℕ} {w x : I→R} {left right : I}
    (span : a+n=c) (first : D.Alone a left) (last : D.Alone c right)
    (hw : D.Row c w) (hx : D.Col a x) :
    w ⬝ᵥ (N^n *ᵥ x)=w right*((N^n) right left*x left) := by
  have mid := D.col_power hx n
  rw [span] at mid
  rw [D.singleton_dot last hw mid,D.singleton_value span first last hx]

end Powers
end RKResearch.Certified.GradedPathHeight.Profile
