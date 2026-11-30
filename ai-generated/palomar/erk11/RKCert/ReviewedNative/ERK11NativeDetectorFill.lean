module
public import RKCert.ReviewedNative.ERK11NativeClockCharts

@[expose] public section

/-! # Native detector responses force every physical tail slot -/
namespace RKResearch.Certified.Graded.ERK11BudgetFive
open RKResearch ERK11PaidPrefix Reverse Polynomial
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]

/-- Include the actual endpoint clock, unlike `charged` for positive
ordinary tap visibility. -/
def detectorCharges (ℓ y v : Fin 16→K) : Finset K := by
  classical
  exact (Finset.univ.image y).filter (fun z=>clockCharge ℓ y v z≠0)

lemma detectorMoment_grouped (ℓ y v : Fin 16→K) (r : ℕ) :
    clockMoment ℓ y v r=∑ z∈detectorCharges ℓ y v,clockCharge ℓ y v z*z^r := by
  classical
  let S : Finset K := Finset.univ.image y
  have e : clockMoment ℓ y v r = ∑ z∈S,clockCharge ℓ y v z*z^r := by
    simp only [clockMoment,clockCharge,row_apply,dotProduct,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single (y i)]
    · simp [clockPart]; ring
    · intro z hz zne
      simp [clockPart,Ne.symm zne]
    · intro no
      exact (no (Finset.mem_image_of_mem y (Finset.mem_univ i))).elim
  rw [e]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro z hz ns
  have hz0 : clockCharge ℓ y v z=0 := by
    by_contra a
    exact ns (Finset.mem_filter.mpr ⟨hz,a⟩)
  rw [hz0,zero_mul]

lemma detect_with_constant (S : Finset K) (c : K→K) (r : ℕ)
    (cap : S.card≤r) (test : ∀ e<r,∑ z∈S,c z*z^e=0) : ∀ z∈S,c z=0 := by
  classical
  intro x hx
  let P := Lagrange.basis S id x
  have d : P.natDegree<r := by
    rw [Lagrange.natDegree_basis (Set.injOn_id _) hx]
    have h := Finset.card_pos.mpr ⟨x,hx⟩
    omega
  have ev : (∑ z∈S,c z*P.eval z)=0 := by
    rw [P.as_sum_range' r d]
    simp only [eval_finsetSum,eval_monomial,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i hi
    have e (z : K) : c z*(P.coeff i*z^i)=P.coeff i*(c z*z^i) := by ring
    simp_rw [e,←Finset.mul_sum]
    rw [test i (Finset.mem_range.mp hi),mul_zero]
  rw [Finset.sum_eq_single x,show P.eval x=1 from Lagrange.eval_basis_self (Set.injOn_id _) hx,mul_one] at ev
  · exact ev
  · intro z hz ne
    rw [show P.eval z=0 from Lagrange.eval_basis_of_ne (v:=id) (Ne.symm ne) hz,mul_zero]
  · intro no
    exact (no hx).elim

lemma clockCharge_nonzero_witness {ℓ y v : Fin 16→K} {z : K}
    (nz : clockCharge ℓ y v z≠0) : ∃ i,y i=z ∧ ℓ i * v i≠0 := by
  classical
  by_contra no
  apply nz
  simp only [clockCharge,row_apply,dotProduct]
  apply Finset.sum_eq_zero
  intro i _
  by_cases eq : y i=z
  · have hz : ℓ i*v i=0 := by
      by_contra bad
      exact no ⟨i,eq,bad⟩
    simpa only [clockPart,if_pos eq] using hz
  · simp only [clockPart,if_neg eq,mul_zero]

private def detectorChargeForm (ℓ y : Fin 16→K) (z : K) : (Fin 16→K) →ₗ[K] K :=
  row (clockPart y z ℓ)

private lemma detectorChargeForm_ap (ℓ y v : Fin 16→K) (z : K) :
    detectorChargeForm ℓ y z v=clockCharge ℓ y v z := by
  classical
  simp only [detectorChargeForm,clockCharge,row_apply,dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  by_cases eq : y i=z <;> simp [clockPart,eq]

private lemma detectorChargeForm_mul (ℓ y v : Fin 16→K) (z : K) :
    detectorChargeForm ℓ y z (diag y v)=z*detectorChargeForm ℓ y z v := by
  classical
  simp only [detectorChargeForm,row_apply,dotProduct,Finset.mul_sum,diag_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases eq : y i=z <;> simp only [clockPart,eq,if_false,if_true,zero_mul,mul_zero] <;> ring

variable [CharZero K] {A : Matrix (Fin 16) (Fin 16) K} {b : Fin 16→K}

/-- A single late column inside a clock-stable part of the actual
initial marked grade cannot be positively visible. -/
lemma isolated_late_no_positive
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasOrder 11 A b)
    {W : Submodule K (Fin 16→K)} (inc : W≤gradeBand A b 0)
    (inv : ∀ v∈W,Ymap A v∈W) {v : Fin 16→K} (hw : v∈W)
    (hv : v∈treeSpace A 5) (late : LateSix v) : ∀ q, 1≤q → q≤5 → tap A b q v=0 := by
  classical
  let y := reflectedClock A
  let S := charged b y v
  let c := clockCharge b y v
  have last := (order_eleven_fin16_paid_frame ha ho).2.2.1
  have cap := charged_clock_card_bound ha ho last inc inv hw (lateAt_ten_of_lateSix late)
    (q:=5) (by decide) (by decide)
  have z4 := native_fin16_penultimate_zero ha ho hv late
  have mom : ∑ z∈S,c z*z^4=0 := by
    rw [←grouped_clockMoments b y v (q:=4) (by decide),native_clockMoment ho hv (by decide),z4,mul_zero]
  have dead : ∀ z∈S,c z=0 := by
    refine clock_power_detect S c 1 4 cap (fun z hz=>(Finset.mem_filter.mp hz).2.1) ?_
    intro e h
    have eo : e=0 := by omega
    rw [eo,Nat.add_zero]
    exact mom
  intro q lo hi
  have e := grouped_clockMoments b y v (q:=q) (by omega)
  rw [native_clockMoment ho hv (by omega)] at e
  change (q.factorial:K)*tap A b q v=∑ z∈S,c z*z^q at e
  rw [Finset.sum_eq_zero (fun z hz=>by rw [dead z hz,zero_mul])] at e
  exact (mul_eq_zero.mp e).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q))

private lemma detector_has_response
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasOrder 11 A b) {L : ℕ} (pos : 1≤L)
    {ℓ ℓ₀ : Fin 16→K} (chart : NativeClockChart A b L ℓ ℓ₀)
    {v : Fin 16→K} (hv : v∈treeSpace A 5) (late : LateSix v)
    (live : ∃ q,1≤q ∧ q≤5 ∧ tap A b q v≠0) :
    (detectorCharges ℓ (reflectedClock A) v).Nonempty := by
  classical
  let y := reflectedClock A
  let W := (row ℓ₀).ker ⊓ ⨅ z : K,(detectorChargeForm ℓ y z).ker
  have chart5 (w : Fin 16→K) := chart.lower 0 (by omega) w
  have inc : W≤gradeBand A b 0 := by
    intro w hw
    have t := Submodule.mem_inf.mp hw
    apply (chart5 w).mpr
    refine ⟨t.1,fun r _=>?_⟩
    rw [detectorMoment_grouped]
    apply Finset.sum_eq_zero
    intro z _
    have all : ∀ z : K,w∈(detectorChargeForm ℓ y z).ker := by simpa only [Submodule.mem_iInf] using t.2
    have g : detectorChargeForm ℓ y z w=0 := all z
    rw [detectorChargeForm_ap] at g
    rw [g,zero_mul]
  have inv : ∀ w∈W,Ymap A w∈W := by
    intro w hw
    obtain ⟨p,g⟩:=Submodule.mem_inf.mp hw
    apply Submodule.mem_inf.mpr
    constructor
    · change row ℓ₀ (Ymap A w)=0
      rw [chart.localized,show row ℓ₀ w=0 from p,mul_zero]
    · simp only [Submodule.mem_iInf]
      intro z
      have all : ∀ z : K,w∈(detectorChargeForm ℓ y z).ker := by simpa only [Submodule.mem_iInf] using g
      change detectorChargeForm ℓ y z (diag y w)=0
      rw [detectorChargeForm_mul,show detectorChargeForm ℓ y z w=0 from all z,mul_zero]
  by_contra no
  have v5 : v∈gradeBand A b 0 := Submodule.mem_sup_left hv
  have hd : v∈W := by
    apply Submodule.mem_inf.mpr
    refine ⟨((chart5 v).mp v5).1,?_⟩
    simp only [Submodule.mem_iInf]
    intro z
    change detectorChargeForm ℓ y z v=0
    rw [detectorChargeForm_ap]
    by_contra hc
    obtain ⟨i,he,_⟩ := clockCharge_nonzero_witness hc
    exact no ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i,Finset.mem_univ _,he⟩,hc⟩⟩
  obtain ⟨q,lo,hi,nz⟩ := live
  exact nz (isolated_late_no_positive ha ho inc inv hd hv late q lo hi)

/-- Original physical tail ordinals. `L=5` names rows 11–16 and `L=4`
names rows 11–15, without renumbering the tableau. -/
def detectorIndex (L : ℕ) (cap : L≤5) (j : Fin (L+1)) : Fin 16 :=
  ⟨10+j.val,by have := j.isLt;omega⟩

set_option maxHeartbeats 2500000 in
/-- Every detector tail slot is occupied and has a distinct actual
clock, forced by positive visibility and the exact native flag. -/
theorem native_detector_fills_tail
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasOrder 11 A b) (L : ℕ) (pos : 1≤L) (cap : L≤5)
    (ℓ ℓ₀ : Fin 16→K) (chart : NativeClockChart A b L ℓ ℓ₀)
    (supp : ∀ i : Fin 16,10+L+1 ≤ i.val → ℓ i=0) :
    Function.Injective (fun j : Fin (L+1)=>reflectedClock A (detectorIndex L cap j)) ∧
    ∃ v∈treeSpace A 5,LateSix v ∧
      (∃ q,1≤q ∧ q≤5 ∧ tap A b q v≠0) ∧
      ∀ j : Fin (L+1), ℓ (detectorIndex L cap j)*v (detectorIndex L cap j)≠0 := by
  classical
  obtain ⟨v,hv,late,m,read⟩ := order_eleven_live_positive_late_tap ha ho
  have lv : ∃ q,1≤q ∧ q≤5 ∧ tap A b q v≠0 :=
    ⟨m.val+1,by omega,by have := m.isLt;omega,read⟩
  let y := reflectedClock A
  let S := detectorCharges ℓ y v
  have some := detector_has_response ha ho pos chart hv late lv
  have mom (r : ℕ) (rL : r<L) : ∑ z∈S,clockCharge ℓ y v z*z^r=0 := by
    rw [←detectorMoment_grouped]
    have g := (chart.lower 0 (by omega) v).mp (Submodule.mem_sup_left hv)
    exact g.2 r (by omega)
  have minCount : L+1≤S.card := by
    by_contra n
    have all := detect_with_constant S (clockCharge ℓ y v) L (by omega) mom
    obtain ⟨z,hz⟩ := some
    exact (Finset.mem_filter.mp hz).2 (all z hz)
  let idx := detectorIndex L cap
  let f : Fin (L+1)→K := fun j=>y (idx j)
  let R : Finset (Fin (L+1)) := Finset.univ.filter (fun j=>ℓ (idx j)*v (idx j)≠0)
  have allS : S⊆R.image f := by
    intro z hz
    have nz := (Finset.mem_filter.mp hz).2
    obtain ⟨i,yi,iv⟩ := clockCharge_nonzero_witness nz
    have i10 : 10 ≤ i.val := by
      by_contra no
      exact iv (by rw [lateAt_ten_of_lateSix late i (by omega),mul_zero])
    have next : i.val < 10+L+1 := by
      by_contra no
      exact iv (by rw [supp i (by omega),zero_mul])
    let j : Fin (L+1) := ⟨i.val-10,by omega⟩
    have eq : idx j=i := Fin.ext (by change 10+(i.val-10)=i.val;omega)
    exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rwa [eq]⟩,
      by change y (idx j)=z; rwa [eq]⟩
  have Rsub : R⊆Finset.univ := Finset.subset_univ _
  have Rbig := minCount.trans ((Finset.card_le_card allS).trans Finset.card_image_le)
  have Re : R=Finset.univ := Finset.eq_of_subset_of_card_le Rsub (by simpa only [Finset.card_univ,Fintype.card_fin] using Rbig)
  have img : (R.image f).card=R.card := by
    have rcard : R.card=L+1 := by rw [Re,Finset.card_univ,Fintype.card_fin]
    have big := minCount.trans (Finset.card_le_card allS)
    have le : (R.image f).card≤R.card := Finset.card_image_le
    omega
  have inj := Finset.injOn_of_card_image_eq img
  refine ⟨fun x y eq=>inj (by simp [Re]) (by simp [Re]) eq,v,hv,late,lv,?_⟩
  intro j
  have jR : j∈R := by rw [Re]; exact Finset.mem_univ _
  exact (Finset.mem_filter.mp jR).2

end
end RKResearch.Certified.Graded.ERK11BudgetFive
