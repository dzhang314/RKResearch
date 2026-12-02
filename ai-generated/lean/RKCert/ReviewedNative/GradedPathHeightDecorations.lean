module

public import RKCert.ReviewedNative.GradedPathHeightMarkedWords

@[expose] public section

/-! Decorate any word length and any singleton cut. An earlier mark
must match the clock on its input height; a later mark must match
the clock one level above its input. The left and right scalars are
never divided by a total word value. -/
namespace RKResearch.Certified.GradedPathHeight.Decorations
open Words
open scoped Matrix
variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K]

/-- `none` is a literal edge, `some z` the shifted diagonal clock. -/
def step (N : Matrix I I K) (c : I→K) : Option K → (I→K) → I→K
  | none => fw N 1
  | some z => diag c z
def costep (N : Matrix I I K) (c : I→K) : Option K → (I→K) → I→K
  | none => bw N 1
  | some z => codiag c z
def column (N : Matrix I I K) (c : I→K) : List (Option K) → (I→K) → I→K
  | [],x => x
  | op::ws,x => column N c ws (step N c op x)
def covector (N : Matrix I I K) (c : I→K) : List (Option K) → (I→K) → I→K
  | [],w => w
  | op::ws,w => costep N c op (covector N c ws w)

theorem adjunction (N : Matrix I I K) (c : I→K) (ws : List (Option K)) (w x : I→K) :
    w ⬝ᵥ column N c ws x=covector N c ws w ⬝ᵥ x := by
  induction ws generalizing x with
  | nil => rfl
  | cons o ws ih =>
    rw [column,ih,covector]
    cases o with
    | none => exact Matrix.dotProduct_mulVec _ _ _
    | some z => exact move_diag _ _ _ _

theorem column_append (N : Matrix I I K) (c : I→K) (early late : List (Option K)) (x : I→K) :
    column N c (early++late) x=column N c late (column N c early x) := by
  induction early generalizing x with
  | nil => rfl
  | cons o ws ih => exact ih (step N c o x)

variable {N : Matrix I I K} {b : I→K} {H : ℕ} (D : Profile N b H) (c : I→K)
omit [Fintype I] [DecidableEq I] in
def Match (r : ℕ) : Option K → Prop
  | none => True
  | some z => ∀ i,D.active i → D.level i=r → c i=z
omit [Fintype I] [DecidableEq I] in
def Aligned (shift : ℕ) : ℕ → List (Option K) → Prop
  | _,[] => True
  | r,o::ws => Match D c (r+shift) o ∧ Aligned shift (r+1) ws

theorem raise_column {r : ℕ} {o : Option K} (good : Match D c r o) {x : I→K} (hx : D.Col r x) :
    D.Col (r+1) (step N c o x) := by
  cases o with
  | none => exact D.col_power hx 1
  | some z => exact D.mark_col hx (fun i a l=>sub_eq_zero.mpr (good i a l))

theorem lower_covector {r : ℕ} {o : Option K} (good : Match D c (r+1) o) {w : I→K} (hw : D.Row (r+1) w) :
    D.Row r (costep N c o w) := by
  cases o with
  | none => exact D.row_power hw
  | some z => exact D.mark_row hw (fun i a l=>sub_eq_zero.mpr (good i a l))

theorem col_scan (ws : List (Option K)) {r : ℕ} (good : Aligned D c 0 r ws) {x : I→K}
    (hx : D.Col r x) : D.Col (r+ws.length) (column N c ws x) := by
  induction ws generalizing r x with
  | nil => exact hx
  | cons o ws ih =>
    obtain ⟨head,tail⟩ := good
    have h := ih tail (raise_column D c head hx)
    change D.Col (r+(ws.length+1)) (column N c ws (step N c o x))
    rwa [show r+(ws.length+1)=r+1+ws.length by omega]

theorem row_scan (ws : List (Option K)) {r : ℕ} (good : Aligned D c 1 r ws) {w : I→K}
    (hw : D.Row (r+ws.length) w) : D.Row r (covector N c ws w) := by
  induction ws generalizing r with
  | nil => exact hw
  | cons o ws ih =>
    obtain ⟨head,tail⟩ := good
    have shift : D.Row ((r+1)+ws.length) w := by
      change D.Row (r+(ws.length+1)) w at hw
      rwa [show r+1+ws.length=r+(ws.length+1) by omega]
    exact lower_covector D c head (ih tail shift)

def read (N : Matrix I I K) (c b : I→K) (ws : List (Option K)) : K := b ⬝ᵥ column N c ws 1

theorem factor_at_singleton {k : ℕ} {i : I} (single : D.Alone k i) (a t : List (Option K))
    (al : a.length=k) (tl : k+t.length=H) (ag : Aligned D c 0 0 a) (tg : Aligned D c 1 k t) :
    read N c b (a++t)=(covector N c t b i)*(column N c a 1 i) := by
  rw [read,column_append,adjunction]
  apply D.singleton_dot single
  · exact row_scan D c t tg (by rw [tl]; exact D.true_row)
  · simpa only [Nat.zero_add,al] using col_scan D c a ag (D.all_col (1:I→K))

/-- All 2×2 minors across the cut vanish. Handles any number of marked
earlier and later sites, not only the five order-eight covariances. -/
theorem cut_determinant {k : ℕ} {i : I} (single : D.Alone k i)
    (a a' t t' : List (Option K)) (al : a.length=k) (al' : a'.length=k)
    (tl : k+t.length=H) (tl' : k+t'.length=H)
    (ag : Aligned D c 0 0 a) (ag' : Aligned D c 0 0 a')
    (tg : Aligned D c 1 k t) (tg' : Aligned D c 1 k t') :
    read N c b (a++t)*read N c b (a'++t')=read N c b (a'++t)*read N c b (a++t') := by
  rw [factor_at_singleton D c single a t al tl ag tg,
    factor_at_singleton D c single a' t' al' tl' ag' tg',
    factor_at_singleton D c single a' t al' tl ag' tg,
    factor_at_singleton D c single a t' al tl' ag tg']
  ac_rfl

end RKResearch.Certified.GradedPathHeight.Decorations
