module
public import RKCert.ReviewedNative.ERK11ChargedClockCutoff
public import RKCert.ReviewedNative.ERK11FloorPenultimateComplete

@[expose] public section

/-! # Short invariant clock closure is incompatible with native ERK11 -/
namespace RKResearch.Certified.Graded.ERK11BudgetFive
open RKResearch ERK11PaidPrefix Reverse
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 16) (Fin 16) K} {b : Fin 16 → K}

/-- Once a clock-invariant band is contained in grade `5+δ` and carries
all native cyclic iterates of grade five up to `δ`, no order-eleven
sixteen-stage tableau exists if `δ≤3`. The charged multiplicities and
all repeated clocks are accounted for by physical clock projections. -/
theorem native_no_short_invariant_closure
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasOrder 11 A b) (δ : ℕ) (small : δ≤3)
    (W : Submodule K (Fin 16→K)) (inc : W≤markedTreeSpace A b (5+δ))
    (inv : ∀ v∈W,Ymap A v∈W)
    (own : ∀ v∈treeSpace A 5,∀ j≤δ,η A v j∈W) : False := by
  classical
  obtain ⟨v,hv,late,m,live⟩:=order_eleven_live_positive_late_tap ha ho
  have h : LateAt 10 v := lateAt_ten_of_lateSix late
  have last := (order_eleven_fin16_paid_frame ha ho).2.2.1
  have pen : tap A b 4 v=0 := native_fin16_penultimate_zero ha ho hv late
  let y := reflectedClock A
  let S (j : ℕ) := charged b y (η A v j)
  let γ (j : ℕ) := clockCharge b y (η A v j)
  have mom (j q : ℕ) (f : j+q≤5) :
      clockMoment b y (η A v j) q=(q.factorial:K)*tap A b (j+q) v := by
    have e := native_clockMoment ho (pow_mem_tree 5 j hv) (q:=q) (by omega)
    rw [tap_then_pow,Nat.add_comm q j] at e
    exact e
  have cb (j : ℕ) (hj : j≤δ) : (S j).card≤δ+1-j := by
    have e := charged_clock_card_bound ha ho last inc inv (own v hv j hj) (h.pow ha j)
      (q:=5-δ) (by omega) (by omega)
    exact e.trans (by omega)
  have nozero (j : ℕ) {z : K} (hz : z∈S j) : z≠0 := (Finset.mem_filter.mp hz).2.1
  have drop (j a N : ℕ) (apos : 0<a) (cap : (S j).card≤N)
      (pay : ∀ e<N,j+(a+e)≤5) (read : ∀ e<N,tap A b (j+(a+e)) v=0) :
      ∀ q,0<q → j+q≤5 → tap A b (j+q) v=0 := by
    have kill : ∀ z∈S j,γ j z=0 := by
      refine clock_power_detect (S j) (γ j) N a cap (fun z hz => nozero j hz) ?_
      intro e he
      have val := grouped_clockMoments b y (η A v j) (q:=a+e) (by omega)
      rw [mom j (a+e) (pay e he),read e he,mul_zero] at val
      exact val.symm
    intro q pos fee
    have u := grouped_clockMoments b y (η A v j) pos
    rw [mom j q fee] at u
    change (q.factorial:K)*tap A b (j+q) v=∑ z∈S j,γ j z*z^q at u
    rw [Finset.sum_eq_zero (fun z hz=>by rw [kill z hz,zero_mul])] at u
    exact (mul_eq_zero.mp u).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q))
  have desc : ∀ t≤δ,∀ r,δ-t+1≤r → r≤5 → tap A b r v=0 := by
    intro t
    induction t with
    | zero =>
      intro _ r low high
      have base := drop δ (4-δ) 1 (by omega) ((cb δ le_rfl).trans (by omega))
        (fun e he=>by omega)
        (fun e he=>by rwa [show δ+(4-δ+e)=4 by omega])
      have fr := base (r-δ) (by omega) (by omega)
      rwa [show δ+(r-δ)=r by omega] at fr
    | succ t ih =>
      intro dt r low high
      let j := δ-(t+1)
      have jδ : j≤δ := by omega
      have jj : j+1=δ-t := by dsimp [j]; omega
      have dz := drop j 2 (δ+1-j) (by decide) (cb j jδ)
        (fun e he=>by omega)
        (fun e he=>ih (by omega) _ (by omega) (by omega))
      have read := dz (r-j) (by dsimp [j];omega) (by omega)
      rwa [show j+(r-j)=r by omega] at read
  exact live (desc δ le_rfl (m.val+1) (by omega) (by have := m.isLt;omega))

end
end RKResearch.Certified.Graded.ERK11BudgetFive
