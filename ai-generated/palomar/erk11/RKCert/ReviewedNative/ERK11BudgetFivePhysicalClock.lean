module
public import RKCert.ReviewedNative.ERK11CausalTapFiltration
public import RKCert.ReviewedNative.ERK11PaidClockWords
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! # Literal clock reads on a cyclic chronological tail -/
namespace RKResearch.Certified.Graded.ERK11BudgetFive
open RKResearch ERK11PaidPrefix
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b v : Fin s → K}
variable {n L g p q j : ℕ}

/-- Zero extension of an actual reflected clock, used to keep the cut
indices natural. Each read theorem proves that the indices it uses are
physical; the value on the nonphysical branch is never used. -/
def physicalY (A : Matrix (Fin s) (Fin s) K) (n : ℕ) : K :=
  if h : n<s then reflectedClock A ⟨n,h⟩ else 0

lemma physicalY_at (A : Matrix (Fin s) (Fin s) K) (n : ℕ) (h : n<s) :
    physicalY A n=reflectedClock A ⟨n,h⟩ := dif_pos h

abbrev η (A : Matrix (Fin s) (Fin s) K) (v : Fin s → K) (j : ℕ) : Fin s → K := (mat A ^ j) v

lemma eta_step (A : Matrix (Fin s) (Fin s) K) (v : Fin s → K) (j : ℕ) :
    mat A (η A v j)=η A v (j+1) := by
  rw [show η A v (j+1)=(mat A^(j+1)) v from rfl,pow_succ']
  rfl

lemma LateAt.Y_head (h : LateAt n v) (hn : n<s) :
    LateAt (n+1) (Ymap A v-physicalY A n•v) := by
  rw [physicalY_at A n hn]
  exact h.diag_sub_head _ hn

lemma LateAt.Y_two_head (h : LateAt n v) (hn : n+1<s) :
    LateAt (n+2) (Ymap A (Ymap A v)-(physicalY A n+physicalY A (n+1))•Ymap A v+
      (physicalY A n*physicalY A (n+1))•v) := by
  rw [physicalY_at A n (by omega),physicalY_at A (n+1) hn]
  exact h.diag_sub_head_two _ hn

lemma tap_head_clock (ha : ∀ i j,i≤j→A i j=0) (hn : n+L+1=s)
    (h : LateAt n v) (eq : q+j=L) :
    tap A b q (Ymap A (η A v j))=physicalY A (n+j)*tap A b L v := by
  have Hj := (h.pow ha j).Y_head (A:=A) (by omega)
  have z := Hj.tap_zero (b:=b) ha q (by omega)
  rw [map_sub,map_smul,smul_eq_mul,tap_then_pow,eq,sub_eq_zero] at z
  exact z

lemma tap_head_clock_two (ha : ∀ i j,i≤j→A i j=0) (hn : n+L+1=s)
    (h : LateAt n v) (eq : q+j=L) :
    tap A b q (Ymap A (Ymap A (η A v j)))=physicalY A (n+j)^2*tap A b L v := by
  have Hj := ((h.pow ha j).Y_head (A:=A) (by omega)).diag (reflectedClock A)
  have z := Hj.tap_zero (b:=b) ha q (by omega)
  rw [map_sub,map_smul,map_sub,map_smul,smul_eq_mul,tap_head_clock ha hn h eq,sub_eq_zero] at z
  rw [z]
  ring

lemma tap_cyclic_one_clock (ho : HasOrder p A b) (hv : v∈treeSpace A g)
    (fee : q+j+g+2≤p) :
    tap A b q (Ymap A (η A v j))=((q+1:ℕ):K)*tap A b (q+j+1) v := by
  rw [tap_one_reflected_clock ho _ (pow_mem_tree g j hv) (by omega),tap_then_pow]
  rw [show q+1+j=q+j+1 by omega]

lemma tap_cyclic_two_clocks (ho : HasOrder p A b) (hv : v∈treeSpace A g)
    (fee : q+j+g+3≤p) :
    tap A b q (Ymap A (Ymap A (η A v j)))=
      ((q+1:ℕ):K)*((q+2:ℕ):K)*tap A b (q+j+2) v := by
  rw [tap_two_reflected_clocks ho (pow_mem_tree g j hv) (by omega),tap_then_pow]
  rw [show q+2+j=q+j+2 by omega]

lemma tap_two_clock_at_penultimate (ha : ∀ i j,i≤j→A i j=0) (ho : HasOrder p A b)
    (hn : n+L+1=s) (fee : g+L+1≤p) (hv : v∈treeSpace A g)
    (h : LateAt n v) (eq : q+j+1=L) :
    let u := physicalY A (n+j)
    let w := physicalY A (n+j+1)
    tap A b q (Ymap A (Ymap A (η A v j))) =
      ((q+1:ℕ):K)*(u+w)*tap A b L v-u*w*tap A b (L-1) v := by
  dsimp only
  have Z := ((h.pow ha j).Y_two_head (A:=A) (by omega)).tap_zero (b:=b) ha q (by omega)
  rw [map_add,map_sub,map_smul,map_smul,smul_eq_mul,tap_then_pow,
    tap_cyclic_one_clock ho hv (by omega),eq,show q+j=L-1 by omega] at Z
  linear_combination Z

/-- Equal adjacent physical clocks already remove the second coordinate
of `(Y-y_j)η_j`, and the paid output gives the exact adjacent equation. -/
theorem equal_actual_adjacent_paid (ha : ∀ i j,i≤j→A i j=0) (ho : HasOrder p A b)
    (hn : n+L+1=s) (fee : g+L+1≤p) (hv : v∈treeSpace A g)
    (h : LateAt n v) (lt : j<L)
    (eq : physicalY A (n+j)=physicalY A (n+j+1)) :
    (((L-j:ℕ):K))*tap A b L v=physicalY A (n+j)*tap A b (L-1) v := by
  have z : LateAt (n+j+2) (Ymap A (η A v j)-physicalY A (n+j)•η A v j) := by
    rw [physicalY_at A (n+j) (by omega)] at eq ⊢
    rw [physicalY_at A (n+j+1) (by omega)] at eq
    exact (h.pow ha j).diag_sub_head_equal _ (by omega) eq
  have a := z.tap_zero (b:=b) ha (L-j-1) (by omega)
  rw [map_sub,map_smul,smul_eq_mul,tap_then_pow,tap_cyclic_one_clock ho hv (by omega),
    show L-j-1+j+1=L by omega,show L-j-1+j=L-1 by omega,
    show L-j-1+1=L-j by omega,sub_eq_zero] at a
  exact a

theorem no_actual_adjacent_endpoints (ha : ∀ i j,i≤j→A i j=0) (ho : HasOrder p A b)
    (hn : n+L+1=s) (fee : g+L+1≤p) (hv : v∈treeSpace A g)
    (h : LateAt n v) (lt : j<L) (live : tap A b L v≠0) :
    ¬ (physicalY A (n+j)=0 ∧ physicalY A (n+j+1)=0) := by
  rintro ⟨a,z⟩
  have q := equal_actual_adjacent_paid ha ho hn fee hv h lt (a.trans z.symm)
  rw [a,zero_mul] at q
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) live) q

lemma commutator_first_physical_cut (ha : ∀ i j,i≤j→A i j=0)
    (h : LateAt n v) (hs : n+j+1<s) :
    let δ := physicalY A (n+j)-physicalY A (n+j+1)
    LateAt (n+j+2) (clockCommutator A (η A v j)-δ•η A v (j+1)) := by
  dsimp only
  have first := ((h.pow ha j).Y_head (A:=A) (by omega)).mat ha
  have second := (h.pow ha (j+1)).Y_head (A:=A) (by omega)
  have third := (h.pow ha (j+1)).mat ha
  have eq : clockCommutator A (η A v j)-
      (physicalY A (n+j)-physicalY A (n+j+1))•η A v (j+1) =
      mat A (Ymap A (η A v j)-physicalY A (n+j)•η A v j)-
      (Ymap A (η A v (j+1))-physicalY A (n+j+1)•η A v (j+1))-
      mat A (η A v (j+1)) := by
    rw [clockCommutator,map_sub,map_smul,eta_step A v j]
    ext a
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [eq]
  exact (first.sub second).sub third

end
end RKResearch.Certified.Graded.ERK11BudgetFive
