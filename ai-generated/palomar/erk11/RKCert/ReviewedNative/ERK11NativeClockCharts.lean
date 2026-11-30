module
public import RKCert.ReviewedNative.ERK11ClockDetectorRecurrence

@[expose] public section

/-! # The three exact native ERK11 reverse clock charts -/
namespace RKResearch.Certified.Graded.ERK11BudgetFive
open RKResearch ERK11PaidPrefix Reverse Module
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 16) (Fin 16) K} {b : Fin 16→K}

omit [CharZero K] in
lemma native_seed_last (ha : ∀ i j,i≤j→A i j=0) (k : ℕ) :
    reflectedStageRow A b k (Fin.last 15) = -(b (Fin.last 15) * (reflectedClock A (Fin.last 15))^(k+1)) := by
  have a : (A.transpose *ᵥ reflectedStageWeight A b k) (Fin.last 15)=0 :=
    transpose_tail_zero (t:=Fin.last 15) ha (fun i hi=>(not_lt_of_ge (Fin.le_last i) hi).elim) le_rfl
  simp only [reflectedStageRow,Pi.sub_apply,Pi.smul_apply,a,smul_zero,zero_sub,reflectedStageWeight]

omit [CharZero K] in
private lemma last_tail_zero {w : Fin 16→K} (h : w (Fin.last 15)=0) : w∈tailZero (Fin.last 15) := by
  apply mem_tailZero.mpr
  intro i hi
  rwa [le_antisymm (Fin.le_last i) hi]

/-- The actual terminal clock is nonendpoint in the unaugmented chart;
this is not an extra hypothesis on the candidate tableau. -/
theorem unmarked_actual_last_nonendpoint (ha : ∀ i j,i≤j→A i j=0) (ho : HasOrder 11 A b)
    (nonzero : firstSeed A b≠0) : reflectedClock A (Fin.last 15)≠0 := by
  intro z
  have seed (k : ℕ) : reflectedStageRow A b k∈tailZero (Fin.last 15) := by
    apply last_tail_zero
    rw [native_seed_last ha k,z,zero_pow (by omega : k+1≠0),mul_zero,neg_zero]
  have cut : ∀ n,back A b n≤tailZero (Fin.last 15) := by
    intro n
    induction n with
    | zero => exact (Submodule.span_singleton_le_iff_mem ..).mpr (seed 0)
    | succ n ih =>
      change _⊔_⊔_⊔_ ≤ _
      refine sup_le (sup_le (sup_le ih ?_) ?_) ((Submodule.span_singleton_le_iff_mem ..).mpr (seed 1))
      · rintro _ ⟨v,hv,rfl⟩
        apply last_tail_zero
        exact transpose_tail_zero (t:=Fin.last 15) ha (fun i hi=>(not_lt_of_ge (Fin.le_last i) hi).elim) le_rfl
      · rintro _ ⟨v,hv,rfl⟩
        apply last_tail_zero
        rw [diag_apply,mem_tailZero.mp (ih hv) _ le_rfl,mul_zero]
  have F := order_eleven_fin16_paid_frame ha ho
  have eq := F.2.2.2.firstNonzero nonzero
  have ins : coordinate (K:=K) (Fin.last 15)∈treeSpace A 5 := by
    apply coordinate_mem_of_annih_zero
    intro w hw
    rw [←eq] at hw
    exact mem_tailZero.mp (cut 4 hw) _ le_rfl
  exact endpoint_coordinate_out ha ho (q:=5) (by decide) (Fin.last 15) F.2.2.1.live
    ((sub_eq_zero.mp z).symm) ins

omit [CharZero K] in
private lemma span_eq_annih_line {V : Submodule K (Fin 16→K)} {ℓ : Fin 16→K}
    (r : finrank K (annih V)=1) (a : ℓ∈annih V) (nz : ℓ≠0) : K∙ℓ=annih V := by
  apply Submodule.eq_of_le_of_finrank_le (Submodule.span_singleton_le_iff_mem .. |>.mpr a)
  rw [finrank_span_singleton nz,r]

omit [CharZero K] in
private lemma row_symm (v w : Fin 16→K) : row v w=row w v := by
  simp only [row_apply,dotProduct_comm]

omit [CharZero K] in
private lemma row_scale (v w : Fin 16→K) (a : K) : row (a•v) w=a*row v w := by
  rw [row_symm,map_smul,smul_eq_mul,row_symm]

omit [CharZero K] in
private lemma column_iff_two_rows {V : Submodule K (Fin 16→K)} {u w : Fin 16→K}
    (eq : K∙u ⊔ K∙w = annih V) (v : Fin 16→K) : v∈V ↔ row u v=0 ∧ row w v=0 := by
  constructor
  · intro hv
    have up : u∈annih V := eq ▸ Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
    have wp : w∈annih V := eq ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    exact ⟨mem_annih.mp up v hv,mem_annih.mp wp v hv⟩
  · rintro ⟨hu,hw⟩
    rw [←annih_annih V]
    apply mem_annih.mpr
    intro r hr
    rw [←eq] at hr
    obtain ⟨x,hx,z,hz,rfl⟩ := Submodule.mem_sup.mp hr
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,row_symm v u,row_symm v w,
      hu,hw,mul_zero,mul_zero,add_zero]

omit [CharZero K] in
private lemma column_iff_single_row {V : Submodule K (Fin 16→K)} {w : Fin 16→K}
    (eq : K∙w=annih V) (v : Fin 16→K) : v∈V ↔ row w v=0 := by
  have e : K∙(0:Fin 16→K) ⊔ K∙w=annih V := by
    rw [Submodule.span_singleton_eq_bot.mpr rfl,bot_sup_eq,eq]
  simpa [row_apply,dotProduct] using column_iff_two_rows e v

structure NativeClockChart (A : Matrix (Fin 16) (Fin 16) K) (b : Fin 16→K)
    (L : ℕ) (ℓ ℓ₀ : Fin 16→K) : Prop where
  localized : ∀ v,row ℓ₀ (Ymap A v)=reflectedClock A (Fin.last 15)*row ℓ₀ v
  top : ∀ v,v∈gradeBand A b L ↔ row ℓ₀ v=0
  lower : ∀ j,j<L → ∀ v,v∈gradeBand A b j ↔
    row ℓ₀ v=0 ∧ ∀ r,r<L-j → clockMoment ℓ (reflectedClock A) v r=0

set_option maxHeartbeats 2000000 in
/-- Every actual sixteen-stage order-eleven tableau belongs to one of
exactly the three rank alternatives used by the detector proof. No
claim that the physical detector clocks are singleton is made here. -/
theorem native_clock_chart (ha : ∀ i j,i≤j→A i j=0) (ho : HasOrder 11 A b) :
    (firstSeed A b=0 ∧ quadraticSeed A b (Fin.last 15)=0 ∧
      NativeClockChart A b 4 (quadraticSeed A b) 0) ∨
    (firstSeed A b (Fin.last 15)≠0 ∧ NativeClockChart A b 5 (firstSeed A b) 0) ∨
    (firstSeed A b (Fin.last 15)≠0 ∧ ∃ ℓ : Fin 16→K,ℓ (Fin.last 15)=0 ∧
      NativeClockChart A b 4 ℓ (firstSeed A b)) := by
  classical
  have last := (order_eleven_fin16_paid_frame ha ho).2.2.1
  have rankA (j : ℕ) (jc : j≤4) := (native_clockBand_eq_grade ha ho j jc).2
  have annihRank (j : ℕ) (jc : j≤4) : finrank K (gradeBand A b j)+finrank K (annih (gradeBand A b j))=16 := by
    simpa only [Fintype.card_fin] using finrank_annih (gradeBand A b j)
  have row0 (v : Fin 16→K) : row (0:Fin 16→K) v=0 := by simp [row_apply,dotProduct]
  have local0 : ∀ v,row (0:Fin 16→K) (Ymap A v)=reflectedClock A (Fin.last 15)*row (0:Fin 16→K) v := by
    intro v
    rw [row0,row0,mul_zero]
  by_cases z : firstSeed A b=0
  · left
    have debit : terminalDebit A b=1 := by simp [terminalDebit,z]
    have lastOne := last.reflected_zero ha z
    have qlast : quadraticSeed A b (Fin.last 15)=0 := by
      change reflectedStageRow A b 1 (Fin.last 15)=0
      rw [native_seed_last ha 1,lastOne]
      simp
    have top : gradeBand A b 4=⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [rankA 4 (by decide),debit,Module.finrank_fin_fun K]
    have pos : quadraticSeed A b≠0 := by
      intro bad
      have dim := back_finrank ha ho 1 (by decide)
      have h0 : back A b 0 = (⊥ : Submodule K (Fin 16→K)) := by
        change K∙firstSeed A b=⊥
        simp [z]
      have h1 : back A b 1 = (⊥ : Submodule K (Fin 16→K)) := by
        change back A b 0 ⊔ (back A b 0).map (mat A.transpose) ⊔ (back A b 0).map (Ymap A) ⊔
          K∙quadraticSeed A b=⊥
        simp [h0,bad]
      rw [h0,h1,finrank_bot] at dim
      omega
    have member : quadraticSeed A b∈annih (gradeBand A b 3) := by
      apply mem_annih.mpr
      intro v hv
      obtain ⟨u,hu,e,he,rfl⟩ := Submodule.mem_sup.mp hv
      have qb : quadraticSeed A b∈back A b 1 := adjointFlag_credit (pairCredit A b) 0 (Submodule.mem_span_singleton_self _)
      have qu := mem_annih.mp (reflectedStageRow_annih ho 8 1 (by decide)) u hu
      have qe := mem_annih.mp (mark_paid_by_backward ha last 1 qb) e he
      rw [map_add,qu,qe,add_zero]
    have d := annihRank 3 (by decide)
    rw [rankA 3 (by decide),debit] at d
    have dline : finrank K (annih (gradeBand A b 3))=1 := by omega
    have eq := span_eq_annih_line dline member pos
    have base (v : Fin 16→K) : v∈gradeBand A b (4-1) ↔ row (0:Fin 16→K) v=0 ∧ row (quadraticSeed A b) v=0 := by
      simpa only [row0,true_and] using column_iff_single_row eq v
    refine ⟨z,qlast,⟨local0,?_,clock_detector_recurrence ha ho 4 (by decide) (by decide) _ _ _ local0 ?_ base⟩⟩
    · intro v
      simp only [top,Submodule.mem_top,row0]
    · intro j hj
      exact clockBand_has_not_stalled ha ho j (by omega)
  · have debit : terminalDebit A b=0 := by simp [terminalDebit,z]
    have mark : terminalMark A b=⊥ := by simp [terminalMark,z]
    have ynz := unmarked_actual_last_nonendpoint ha ho z
    have slast : firstSeed A b (Fin.last 15)≠0 := by
      change reflectedStageRow A b 0 (Fin.last 15)≠0
      rw [native_seed_last ha 0,show 0+1=1 by decide,pow_one]
      exact neg_ne_zero.mpr (mul_ne_zero last.live ynz)
    have h₉ : firstSeed A b∈annih (gradeBand A b 4) := by
      change firstSeed A b∈annih (treeSpace A 9 ⊔ terminalMark A b)
      rw [mark,sup_bot_eq]
      exact reflectedStageRow_annih ho 9 0 (by decide)
    have f₉ := annihRank 4 (by decide)
    rw [rankA 4 (by decide),debit] at f₉
    have dline : finrank K (annih (gradeBand A b 4))=1 := by omega
    have eq₉ := span_eq_annih_line dline h₉ z
    by_cases inv : ∀ v∈gradeBand A b 4,Ymap A v∈gradeBand A b 4
    · right;right
      have yl : Ymap A (firstSeed A b)∈K∙firstSeed A b := by
        rw [eq₉]
        exact annih_map_diag inv (Submodule.mem_map_of_mem h₉)
      obtain ⟨a,ae⟩ := Submodule.mem_span_singleton.mp yl
      have ae' := congrFun ae (Fin.last 15)
      change a*firstSeed A b (Fin.last 15)=reflectedClock A (Fin.last 15)*firstSeed A b (Fin.last 15) at ae'
      have ay := mul_right_cancel₀ slast ae'
      have localw (v : Fin 16→K) : row (firstSeed A b) (Ymap A v)=
          reflectedClock A (Fin.last 15)*row (firstSeed A b) v := by
        rw [←row_diag,←ae,row_scale,ay]
      let V := annih (gradeBand A b 3)
      have rV0 := annihRank 3 (by decide)
      change finrank K (gradeBand A b 3)+finrank K V=16 at rV0
      rw [rankA 3 (by decide),debit] at rV0
      have rV : finrank K V=2 := by omega
      have into : K∙firstSeed A b≤V := by
        rw [eq₉]
        exact annih_antitone (gradeBand_mono A b (by decide : 3≤4))
      have ex : ∃ w∈V,w∉K∙firstSeed A b := by
        by_contra! no
        have inc : V≤K∙firstSeed A b := no
        have eq : V=K∙firstSeed A b := le_antisymm inc into
        rw [eq,finrank_span_singleton z] at rV
        omega
      obtain ⟨w,hw,ind⟩ := ex
      let a' := w (Fin.last 15)/firstSeed A b (Fin.last 15)
      let ℓ := w-a'•firstSeed A b
      have lm : ℓ∈V := V.sub_mem hw ((K∙firstSeed A b).smul_mem a' (Submodule.mem_span_singleton_self _) |> into)
      have llast : ℓ (Fin.last 15)=0 := by
        change w (Fin.last 15)-a'*firstSeed A b (Fin.last 15)=0
        rw [show a'*firstSeed A b (Fin.last 15)=w (Fin.last 15) from div_mul_cancel₀ _ slast,sub_self]
      have lno : ℓ∉K∙firstSeed A b := by
        intro bad
        apply ind
        have h := (K∙firstSeed A b).add_mem bad ((K∙firstSeed A b).smul_mem a' (Submodule.mem_span_singleton_self _))
        simpa only [ℓ,sub_add_cancel] using h
      have eq₈ : K∙firstSeed A b ⊔ K∙ℓ=V := by
        apply Submodule.eq_of_le_of_finrank_le (sup_le into (Submodule.span_singleton_le_iff_mem .. |>.mpr lm))
        rw [Submodule.finrank_sup_span_singleton lno,finrank_span_singleton z,rV]
      exact ⟨slast,ℓ,llast,⟨localw,column_iff_single_row eq₉,
        clock_detector_recurrence ha ho 4 (by decide) (by decide) _ _ _ localw
          (fun j hj=>clockBand_has_not_stalled ha ho j (by omega)) (column_iff_two_rows eq₈)⟩⟩
    · right;left
      have strict : gradeBand A b 4 < gradeBand A b 5 := by
        refine lt_of_le_of_ne (gradeBand_mono A b (by decide)) ?_
        intro e
        apply inv
        intro v hv
        rw [e]
        exact markedTreeSpace_Y ha last 9 v hv
      have dim := Submodule.finrank_lt_finrank_of_lt strict
      rw [rankA 4 (by decide),debit] at dim
      have top : gradeBand A b 5=⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [Module.finrank_fin_fun K]
        have h := Submodule.finrank_le (gradeBand A b 5)
        rw [Module.finrank_fin_fun K] at h
        omega
      refine ⟨slast,⟨local0,?_,clock_detector_recurrence ha ho 5 (by decide) (by decide) _ _ _ local0 ?_ ?_⟩⟩
      · intro v
        simp only [top,Submodule.mem_top,row0]
      · intro j hj
        rwa [←hj]
      · intro v
        simpa only [row0,true_and] using column_iff_single_row eq₉ v

end
end RKResearch.Certified.Graded.ERK11BudgetFive
