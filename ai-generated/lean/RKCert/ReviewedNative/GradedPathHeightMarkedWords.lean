module

public import RKCert.ReviewedNative.GradedPathHeightWindows
public import Mathlib.Algebra.Field.Basic

@[expose] public section

/-! One- and two-mark physical words of cost seven. Between marks every
power is the ordinary power of the literal edge matrix, including skips
and cancellations. Neither side of a dot product is normalized. -/
namespace RKResearch.Certified.GradedPathHeight.Words
open scoped Matrix BigOperators

variable {I R : Type*} [Fintype I] [DecidableEq I] [Field R]

def fw (N : Matrix I I R) (n : ℕ) (x : I→R) : I→R := N^n *ᵥ x
def bw (N : Matrix I I R) (n : ℕ) (r : I→R) : I→R := r ᵥ* N^n
def diag (c : I→R) (z : R) (x : I→R) : I→R := fun i=>(c i-z)*x i
def codiag (c : I→R) (z : R) (r : I→R) : I→R := fun i=>r i*(c i-z)

theorem fw_fw (N : Matrix I I R) (m n : ℕ) (x : I→R) :
    fw N m (fw N n x)=fw N (m+n) x := by
  exact (Matrix.mulVec_mulVec x (N^m) (N^n)).trans (by change (N^m*N^n) *ᵥ x=N^(m+n) *ᵥ x; rw [pow_add])
theorem bw_bw (N : Matrix I I R) (m n : ℕ) (w : I→R) :
    bw N n (bw N m w)=bw N (m+n) w := by
  exact (Matrix.vecMul_vecMul w (N^m) (N^n)).trans (by change w ᵥ* (N^m*N^n)=w ᵥ* N^(m+n); rw [pow_add])

theorem pop (N : Matrix I I R) (w x : I→R) {m n t : ℕ} (e : m+n=t) :
    w ⬝ᵥ fw N t x=bw N m w ⬝ᵥ fw N n x := by
  rw [← e,←fw_fw]
  exact Matrix.dotProduct_mulVec w _ _

omit [DecidableEq I] in
theorem move_diag (w c x : I→R) (z : R) : w ⬝ᵥ diag c z x=codiag c z w ⬝ᵥ x := by
  unfold dotProduct
  simp only [diag,codiag,mul_assoc]

def early (N : Matrix I I R) (c : I→R) (r k : ℕ) (z : R) (x : I→R) :=
  fw N (k-r-1) (diag c z x)
def late (N : Matrix I I R) (c : I→R) (k t : ℕ) (z : R) (w : I→R) :=
  bw N (t-k-1) (codiag c z w)

def oneRead (N : Matrix I I R) (c b : I→R) (r : ℕ) (z : R) :=
  b ⬝ᵥ fw N (6-r) (diag c z (fw N r 1))
def twoRead (N : Matrix I I R) (c b : I→R) (r t : ℕ) (z y : R) :=
  b ⬝ᵥ fw N (6-t) (diag c y (early N c r t z (fw N r 1)))

theorem early_one (N : Matrix I I R) (c b : I→R) {r k : ℕ} (lt : r<k) (up : k≤7) (z : R) :
    oneRead N c b r z=bw N (7-k) b ⬝ᵥ early N c r k z (fw N r 1) :=
  pop N _ _ (by omega)

theorem early_two (N : Matrix I I R) (c b : I→R) {r t k : ℕ} (lt : t<k) (up : k≤7) (z y : R) :
    twoRead N c b r t z y=bw N (7-k) b ⬝ᵥ early N c t k y (early N c r t z (fw N r 1)) :=
  pop N _ _ (by omega)

theorem late_one (N : Matrix I I R) (c b : I→R) {k t : ℕ} (lt : k<t) (up : t≤7) (y : R) :
    oneRead N c b (t-1) y=late N c k t y (bw N (7-t) b) ⬝ᵥ fw N k 1 := by
  unfold oneRead
  rw [show 6-(t-1)=7-t by omega]
  change b ⬝ᵥ N^(7-t) *ᵥ _=_
  rw [Matrix.dotProduct_mulVec]
  change bw N (7-t) b ⬝ᵥ diag c y _=_
  rw [move_diag]
  exact pop N _ _ (by omega)

theorem late_two (N : Matrix I I R) (c b : I→R) {k s t : ℕ}
    (hs : k<s) (ht : s<t) (up : t≤7) (z y : R) :
    twoRead N c b (s-1) (t-1) z y=late N c k s z (late N c s t y (bw N (7-t) b)) ⬝ᵥ fw N k 1 := by
  unfold twoRead
  rw [show 6-(t-1)=7-t by omega]
  change b ⬝ᵥ N^(7-t) *ᵥ _=_
  rw [Matrix.dotProduct_mulVec]
  change bw N (7-t) b ⬝ᵥ diag c y _=_
  rw [move_diag]
  change codiag c y (bw N (7-t) b) ⬝ᵥ N^(t-1-(s-1)-1) *ᵥ _=_
  rw [show t-1-(s-1)-1=t-s-1 by omega, Matrix.dotProduct_mulVec]
  change late N c s t y (bw N (7-t) b) ⬝ᵥ diag c z _=_
  rw [move_diag]
  exact pop N _ _ (by omega)

/-- The marked outer word factors through the *entire* middle power
between levels k and l. No predicate here asserts that an individual
path through that interval survives. -/
theorem outer_split (N : Matrix I I R) (c b : I→R) {r k l t : ℕ}
    (hr : r<k) (hk : k≤l) (hl : l<t) (up : t≤7) (x y : R) :
    twoRead N c b r (t-1) x y=late N c l t y (bw N (7-t) b) ⬝ᵥ
      fw N (l-k) (early N c r k x (fw N r 1)) := by
  unfold twoRead
  rw [show 6-(t-1)=7-t by omega]
  change b ⬝ᵥ N^(7-t) *ᵥ _=_
  rw [Matrix.dotProduct_mulVec]
  change bw N (7-t) b ⬝ᵥ diag c y _=_
  rw [move_diag]
  unfold early late
  rw [fw_fw]
  exact pop N _ _ (by omega)

end RKResearch.Certified.GradedPathHeight.Words
