module
public import ERK12BetaOneUnmarkedSpread
public import ERK12BetaBudgetFiveComplete
public import RKCert.ReviewedNative.ERK11ClockCharge
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.WeightedNative

open RKResearch Reverse ERK11PaidPrefix ERK11BudgetFive
open scoped Matrix

noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- Physical pooled clock moments and weighted taps are related by
the actual rising factor, not by an assumed ordinary row. -/
theorem beta_native_clockMoment {s m r g q : ℕ} {A : Matrix (Fin s) (Fin s) K}
    {b v : Fin s→K} (ho : HasBetaOrder m r A b) (hv : v∈treeSpace A g) (fee : q+g+1≤r) :
    clockMoment b (reflectedClock A) v q=betaRise K m q*tap A b q v := by
  rw [←beta_reflectedProbe_tap ho q g v hv fee]
  simp only [clockMoment,reflectedProbe,row_apply,dotProduct,pow_zero,mul_one]
  apply Finset.sum_congr rfl
  intro i _
  ring

variable {A : Matrix (Fin 16) (Fin 16) K} {b : Fin 16→K} {r : ℕ}

/-- A true late column whose separate clock parts are also genuine E5
cannot have any positive tap through five. Only physical row eleven
can feed a paid fifth tap in such an individual nonzero clock part. -/
theorem beta_one_late_no_positive_with_clock_parts (ha : ∀ i j,i≤j→A i j=0)
    (ho : HasBetaOrder 1 r A b) (paid : 11≤r)
    {v : Fin 16→K} (hv : v∈treeSpace A 5) (late : LateSix v)
    (parts : ∀ z : K,clockPart (reflectedClock A) z v∈treeSpace A 5)
    (q : ℕ) (pos : 0<q) (qp : q≤5) : tap A b q v=0 := by
  classical
  have hl := beta_lateAt_ten_of_lateSix late
  let y := reflectedClock A
  let S := charged b y v
  let mass := clockCharge b y v
  have nz (z : K) (hz : z∈S) : z≠0 := (Finset.mem_filter.mp hz).2.1
  have sub : S⊆{y (10:Fin 16)} := by
    intro z hz
    let u := clockPart y z v
    have hu : u∈treeSpace A 5 := parts z
    have lu : LateAt 10 u := by
      intro i hi
      simp only [u,clockPart,hl i hi,ite_self]
    have charge : mass z≠0 := (Finset.mem_filter.mp hz).2.2
    have read := beta_native_clockMoment ho hu (q:=5) (by omega)
    change clockMoment b y u 5=betaRise K 1 5*tap A b 5 u at read
    rw [show u=clockPart y z v from rfl,component_clockMoment] at read
    have top : tap A b 5 u≠0 := by
      intro no
      rw [no,mul_zero] at read
      exact (mul_ne_zero charge (pow_ne_zero _ (nz z hz))) read
    have lead : u (10:Fin 16)≠0 := by
      intro zero
      exact top ((lu.next (by decide : 10<16) zero).tap_zero ha 5 (by decide))
    have cz : y (10:Fin 16)=z := by
      by_contra different
      exact lead (by simp only [u,clockPart,if_neg different])
    exact Finset.mem_singleton.mpr cz.symm
  have one : S.card≤1 := by
    have card := Finset.card_le_card sub
    simpa only [Finset.card_singleton] using card
  have four := grouped_clockMoments b y v (q:=4) (by decide)
  rw [beta_native_clockMoment ho hv (q:=4) (by omega),
    beta_one_fin16_penultimate_zero ha ho paid hv late,mul_zero] at four
  have kill : ∀ z∈S,mass z=0 := by
    apply clock_power_detect S mass 1 4 one nz
    intro e he
    have zero : e=0 := by omega
    simpa only [zero,Nat.add_zero,mass,S] using four.symm
  have hq := grouped_clockMoments b y v (q:=q) pos
  rw [beta_native_clockMoment ho hv (q:=q) (by omega)] at hq
  change betaRise K 1 q*tap A b q v=∑ z∈S,mass z*z^q at hq
  rw [Finset.sum_eq_zero (fun z hz=>by rw [kill z hz,zero_mul])] at hq
  exact (mul_eq_zero.mp hq).resolve_left (betaRise_ne_zero 1 _)

/-- The δ=0 fixed bank branch has all Parts in E5 by stability. -/
theorem beta_one_fixed_clock_cutoff (ha : ∀ i j,i≤j→A i j=0)
    (ho : HasBetaOrder 1 r A b) (paid : 11≤r)
    (st : (treeSpace A 5).map (diag (reflectedClock A))≤treeSpace A 5) : False := by
  obtain ⟨v,hv,late,k,visible⟩ := beta_one_eleven_earns_positive_late_tap (s:=15) ha ho paid cutTen
  have parts (z : K) : clockPart (reflectedClock A) z v∈treeSpace A 5 :=
    clockPart_mem (fun _ hw=>st (Submodule.mem_map_of_mem hw)) hv z
  exact visible (beta_one_late_no_positive_with_clock_parts ha ho paid hv late parts (k.val+1)
    (by omega) (by have :=k.isLt;omega))

/-- Exactly five numerical active labels on the true weighted first
seed are excluded; the wider-label chronological chart stays separate. -/
theorem beta_one_exact_five_labels_false (ha : ∀ i j,i≤j→A i j=0)
    (ho : HasBetaOrder 1 r A b) (paid : 11≤r) (five : (betaOneSites A b).card=5) : False :=
  beta_one_fixed_clock_cutoff ha ho paid (beta_one_fixed_five_clock_stable ha ho paid five)

#print axioms beta_native_clockMoment
#print axioms beta_one_late_no_positive_with_clock_parts
#print axioms beta_one_fixed_clock_cutoff
#print axioms beta_one_exact_five_labels_false

end
end RKResearch.Certified.Graded.WeightedNative
end
