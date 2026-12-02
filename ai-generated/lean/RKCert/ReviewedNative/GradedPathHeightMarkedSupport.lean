module

public import RKCert.ReviewedNative.GradedPathHeightMarkedWords

@[expose] public section
namespace RKResearch.Certified.GradedPathHeight.Words
open scoped Matrix BigOperators
variable {I R : Type*} [Fintype I] [DecidableEq I] [Field R]
variable {N : Matrix I I R} {b : I→R} (D : Profile N b 7) (c : I→R)

theorem start (k : ℕ) : D.Col k (fw N k 1) := by
  simpa only [Nat.zero_add,fw] using D.col_power (D.all_col (1 : I→R)) k

theorem finish {k : ℕ} (hk : k≤7) : D.Row k (bw N (7-k) b) := by
  apply D.row_power
  rw [show k+(7-k)=7 by omega]
  exact D.true_row

theorem early_up {q k : ℕ} {i : I} {x : I→R} (lt : q<k)
    (atq : D.Alone q i) (hx : D.Col q x) : D.Col k (early N c q k (c i) x) := by
  have m : D.Col (q+1) (diag c (c i) x) :=
    D.mark_col hx (fun j hj eq=>by rw [atq.2.2 j hj eq,sub_self])
  have n:=D.col_power m (k-q-1)
  rw [show q+1+(k-q-1)=k by omega] at n
  exact n

theorem late_down {k t : ℕ} {i : I} {w : I→R} (lt : k<t)
    (att : D.Alone t i) (hw : D.Row t w) : D.Row k (late N c k t (c i) w) := by
  have j : t-1+1=t := by omega
  have m : D.Row (t-1) (codiag c (c i) w) := by
    apply D.mark_row (a:=t-1) (c:=fun j=>c j-c i) (by simpa only [j] using hw)
    intro l hl e
    rw [j] at e
    rw [att.2.2 l hl e,sub_self]
  apply D.row_power
  rw [show k+(t-k-1)=t-1 by omega]
  exact m

theorem scalar_cut {k : ℕ} {i : I} (hk : k≤7) (atK : D.Alone k i) :
    b ⬝ᵥ fw N 7 1=bw N (7-k) b i*fw N k 1 i := by
  rw [pop N b 1 (show (7-k)+k=7 by omega)]
  exact D.singleton_dot atK (finish D hk) (start D k)

theorem zero_early_one {q k : ℕ} {j i : I} (lt : q<k) (up : k≤7)
    (Q : D.Alone q j) (K : D.Alone k i) (z : bw N (7-k) b i=0) :
    oneRead N c b q (c j)=0 := by
  rw [early_one N c b lt up, D.singleton_dot K (finish D up) (early_up D c lt Q (start D q)),z,zero_mul]

theorem zero_early_two {r q k : ℕ} {l j i : I} (lr : r<q) (lq : q<k) (up : k≤7)
    (X : D.Alone r l) (Q : D.Alone q j) (K : D.Alone k i) (z : bw N (7-k) b i=0) :
    twoRead N c b r q (c l) (c j)=0 := by
  rw [early_two N c b lq up, D.singleton_dot K (finish D up)
    (early_up D c lq Q (early_up D c lr X (start D r))),z,zero_mul]

theorem zero_late_one {k t : ℕ} {i j : I} (lt : k<t) (up : t≤7)
    (K : D.Alone k i) (T : D.Alone t j) (z : fw N k 1 i=0) :
    oneRead N c b (t-1) (c j)=0 := by
  rw [late_one N c b lt up, D.singleton_dot K (late_down D c lt T (finish D up)) (start D k),z,mul_zero]

theorem zero_late_two {k s t : ℕ} {i j l : I} (ls : k<s) (lt : s<t) (up : t≤7)
    (K : D.Alone k i) (S : D.Alone s j) (T : D.Alone t l) (z : fw N k 1 i=0) :
    twoRead N c b (s-1) (t-1) (c j) (c l)=0 := by
  rw [late_two N c b ls lt up, D.singleton_dot K
    (late_down D c ls S (late_down D c lt T (finish D up))) (start D k),z,mul_zero]

theorem outer_zero {a k l d : ℕ} {ia ik il id : I}
    (ak : a<k) (kl : k<l) (ld : l<d) (up : d≤7)
    (A : D.Alone a ia) (K : D.Alone k ik) (L : D.Alone l il) (T : D.Alone d id)
    (unit : fw N k 1 ik≠0) (zero : fw N l 1 il=0) :
    twoRead N c b a (d-1) (c ia) (c id)=0 := by
  have span : k+(l-k)=l := by omega
  have inner : fw N l 1 il=(N^(l-k)) il ik*fw N k 1 ik := by
    rw [←D.singleton_value span K L (start D k)]
    change fw N l 1 il=fw N (l-k) (fw N k 1) il
    rw [fw_fw,show l-k+k=l by omega]
  have gap : (N^(l-k)) il ik=0 := (mul_eq_zero.mp (inner.symm.trans zero)).resolve_right unit
  rw [outer_split N c b ak kl.le ld up]
  change _ ⬝ᵥ ((N^(l-k)) *ᵥ _)=0
  rw [D.two_cut span K L (late_down D c ld T (finish D up)) (early_up D c ak A (start D a)),
    gap,zero_mul,mul_zero]

end RKResearch.Certified.GradedPathHeight.Words
