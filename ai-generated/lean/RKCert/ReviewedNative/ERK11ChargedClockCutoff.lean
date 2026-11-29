module
public import RKCert.ReviewedNative.ERK11ClockCharge
public import RKCert.ReviewedNative.ERK11BudgetFivePhysicalClock
public import RKCert.ReviewedNative.OptionalTerminalMark
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-! # Native maximal-delay clock cutoff, with the literal optional mark -/
namespace RKResearch.Certified.Graded.ERK11BudgetFive
open RKResearch ERK11PaidPrefix Reverse
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b w : Fin (s+1) → K}

theorem coordinate_last_late : LateAt s (coordinate (K:=K) (Fin.last s)) := by
  intro i hi
  have ne : i≠Fin.last s := by
    intro e
    subst i
    exact (lt_irrefl s) hi
  exact @Pi.single_eq_of_ne (Fin (s+1)) (fun _ => K) _ (Classical.decEq _) _ _ ne (1:K)

theorem terminalMark_mat_zero (ha : ∀ i j,i≤j→A i j=0) (h : w∈terminalMark A b) : mat A w=0 := by
  by_cases hz : firstSeed A b=0
  · rw [terminalMark,ite_eq_left hz] at h
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp h
    rw [map_smul,((coordinate_last_late (K:=K) (s:=s)).mat ha).all_zero le_rfl,smul_zero]
  · rw [terminalMark,ite_eq_right hz] at h
    rw [(Submodule.mem_bot K).mp h,map_zero]

theorem terminalMark_tap_positive_zero (ha : ∀ i j,i≤j→A i j=0)
    (h : w∈terminalMark A b) {q : ℕ} (pos : 0<q) : tap A b q w=0 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [tap_succ,terminalMark_mat_zero ha h,map_zero]

theorem terminalMark_positive_clock_vector_zero (ha : ∀ i j,i≤j→A i j=0)
    (last : LastActive b (Fin.last s)) (h : w∈terminalMark A b) {q : ℕ} (pos : 0<q) :
    (fun i => (reflectedClock A i)^q*w i)=0 := by
  by_cases hz : firstSeed A b=0
  · rw [terminalMark,ite_eq_left hz] at h
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp h
    ext i
    change (reflectedClock A i)^q*(a*coordinate (K:=K) (Fin.last s) i)=0
    by_cases eq : i=Fin.last s
    · subst i
      have ye : reflectedClock A (Fin.last s)=0 := by
        change (1:K)-nodes A (Fin.last s)=0
        rw [last.node_eq_one ha hz,sub_self]
      rw [ye,zero_pow pos.ne',zero_mul]
    · have z : coordinate (K:=K) (Fin.last s) i=0 :=
        @Pi.single_eq_of_ne (Fin (s+1)) (fun _ => K) _ (Classical.decEq _) _ _ eq (1:K)
      rw [z,mul_zero,mul_zero]
  · rw [terminalMark,ite_eq_right hz] at h
    rw [(Submodule.mem_bot K).mp h]
    ext i
    exact mul_zero _

theorem markedTreeSpace_Y (ha : ∀ i j,i≤j→A i j=0) (last : LastActive b (Fin.last s))
    (g : ℕ) : ∀ w∈markedTreeSpace A b g,Ymap A w∈markedTreeSpace A b (g+1) := by
  intro w hw
  obtain ⟨u,hu,z,hz,rfl⟩ := Submodule.mem_sup.mp hw
  have t := terminalMark_positive_clock_vector_zero ha last hz (q:=1) (by decide)
  have eq : Ymap A z=0 := by
    change (fun i=>reflectedClock A i*z i)=0
    simpa only [pow_one] using t
  rw [map_add,eq,add_zero]
  exact Submodule.mem_sup_left (Ymap_mem_tree hu)

theorem markedTreeSpace_mat (ha : ∀ i j,i≤j→A i j=0) (g : ℕ) :
    ∀ w∈markedTreeSpace A b g,mat A w∈markedTreeSpace A b (g+1) := by
  intro w hw
  obtain ⟨u,hu,z,hz,rfl⟩ := Submodule.mem_sup.mp hw
  rw [map_add,terminalMark_mat_zero ha hz,add_zero]
  exact Submodule.mem_sup_left (mat_treeSpace A g hu)

variable {p g q n : ℕ}

theorem native_marked_clockMoment (ha : ∀ i j,i≤j→A i j=0)
    (ho : HasOrder p A b) (last : LastActive b (Fin.last s))
    (hw : w∈markedTreeSpace A b g) (pos : 0<q) (fee : q+g+1≤p) :
    clockMoment b (reflectedClock A) w q=(q.factorial:K)*tap A b q w := by
  obtain ⟨u,hu,z,hz,rfl⟩ := Submodule.mem_sup.mp hw
  let f := (row b).comp (diag (fun i=>(reflectedClock A i)^q))
  have zu : f u=(q.factorial:K)*tap A b q u := native_clockMoment ho hu fee
  have zz : f z=0 := by
    change row b (fun i=>(reflectedClock A i)^q*z i)=0
    rw [terminalMark_positive_clock_vector_zero ha last hz pos,map_zero]
  change f (u+z)=_
  rw [map_add,zu,zz,add_zero,map_add,terminalMark_tap_positive_zero ha hz pos,add_zero]

/-- Every nonendpoint clock with nonzero actual output on an invariant
late column appears physically before the remaining top-path cutoff.
Counting such clock classes never counts a repeated site twice. -/
theorem charged_clock_card_bound (ha : ∀ i j,i≤j→A i j=0)
    (ho : HasOrder p A b) (last : LastActive b (Fin.last s))
    {W : Submodule K (Fin (s+1)→K)} (inc : W≤markedTreeSpace A b g)
    (inv : ∀ v∈W,Ymap A v∈W) (hw : w∈W) (h : LateAt n w)
    (fee : q+g+1≤p) (pos : 0<q) :
    (charged b (reflectedClock A) w).card≤(s+1-q)-n := by
  classical
  let T := Finset.Ico n (s+1-q)
  have incT : charged b (reflectedClock A) w ⊆ T.image (physicalY A) := by
    intro z hz
    obtain ⟨_,hz0,hch⟩ := Finset.mem_filter.mp hz
    let u := clockPart (reflectedClock A) z w
    have uw : u∈W := clockPart_mem inv hw z
    have hread := native_marked_clockMoment ha ho last (inc uw) pos fee
    rw [component_clockMoment] at hread
    have top : tap A b q u≠0 := by
      intro t
      rw [t,mul_zero] at hread
      exact (mul_ne_zero hch (pow_ne_zero q hz0)) hread
    have early : ∃ i : Fin (s+1),i.val < s+1-q ∧ u i≠0 := by
      by_contra no
      have zu : LateAt (s+1-q) u := by
        intro i hi
        by_contra z0
        exact no ⟨i,hi,z0⟩
      exact top (zu.tap_zero ha q (by omega))
    obtain ⟨i,hi,hi0⟩ := early
    have clock : reflectedClock A i=z := by
      by_contra nc
      exact hi0 (by simp only [u,clockPart,if_neg nc])
    have no : n ≤ i.val := by
      by_contra nn
      have il : i.val < n := by omega
      exact hi0 (by simp only [u,clockPart,if_pos clock,h i il])
    apply Finset.mem_image.mpr
    refine ⟨i.val,Finset.mem_Ico.mpr ⟨no,hi⟩,?_⟩
    rw [physicalY_at A i.val i.isLt]
    exact clock
  calc
    _ ≤ (T.image (physicalY A)).card := Finset.card_le_card incT
    _ ≤ T.card := Finset.card_image_le
    _ = _ := Nat.card_Ico _ _

end
end RKResearch.Certified.Graded.ERK11BudgetFive
