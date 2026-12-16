module

public import RKCert.ReviewedNative.Chronological.AnchoredTwoSlackReduction
public import RKCert.ReviewedNative.Chronological.DIRKWordEarlyCount
public import RKCert.ReviewedNative.Chronological.WordRankStep
import RKCert.ReviewedNative.ChangeCoefficients
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

public section

/-! # The two-slack word ledger, with its remaining local gates explicit -/

namespace RKResearch.Certified.Graded.Chronological

open RKResearch Module Reverse
open scoped BigOperators

universe u

set_option maxHeartbeats 1200000

/-- The outstanding grade-eighteen third gain. The units used by its
seventeen-input bank are supplied by word order, not second-order assumptions. -/
@[expose] def DirkThirdGain18Rule (K : Type u) [Field K] : Prop :=
  (∀ n : ℕ, 0 < n → n ≤ 34 → (n:K) ≠ 0) → ResidualBandRankRule K 17 3 0

/-- The two unresolved large-gain geometries at the exact two-slack width. -/
@[expose] def ResidualBand.RemainingTwoSlackCases {K : Type u} [Field K] {d g : ℕ}
    (P : ResidualBand K d g) : Prop :=
  let T := P.bandTransport.vecMulLinear
  let C := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
  let e := rowEnd T (C ⊓ annih P.W)
  let a := e (g-1)+1
  let b := e g
  let p := b+1
  let c := e (g+1)
  a=g*g+g+1 ∧ c=g*g+5*g ∧ rowIngress T 0 a b=g ∧
    ((rowIngress T 0 p c=g ∧ b+1=a+2*g ∧ c+1=p+2*g) ∨
     (rowIngress T 0 p c=g-1 ∧ b=a+2*g ∧ c+2=p+2*g))

/-- Only the two exact remaining actual allocations are assumed here. -/
@[expose] def DirkTwoSlackLastExits (K : Type u) [Field K] : Prop :=
  ∀ {d g : ℕ} (P : ResidualBand K d g), 3 ≤ g → d+1=2*g*g+5*g →
    P.x 0=0 → (∀ w∈P.W, w 0=0) →
    (∀ n : ℕ, 0 < n → n ≤ 2*d → (n:K) ≠ 0) → P.TopPaid →
    (∀ i j, i.val < j.val → P.B i j=0) → P.RemainingTwoSlackCases → False

private theorem rank_of_two_slack_exact_width {K : Type u} [Field K] {d g k : ℕ}
    (P : ResidualBand K d g) (last : DirkTwoSlackLastExits K) (large : 4 ≤ k)
    (width : d+1=2*k*k+k-3) (anchor : P.x 0=0)
    (origin : ∀ w∈P.W, w 0=0) (units : ∀ n : ℕ, 0 < n → n ≤ 2*d → (n:K) ≠ 0)
    (top : P.TopPaid) (tri : ∀ i j, i.val < j.val → P.B i j=0) : k ≤ g := by
  by_contra! small
  let r := k-1
  let Q : ResidualBand K d r :=
    ⟨P.h,P.x,P.B,P.W,P.rank.trans (by dsimp only [r]; omega),P.independent,
      P.clockDefect,P.primDefect⟩
  have rk : r+1=k := Nat.sub_add_cancel (by omega)
  have expand : 2*k*k+k=2*r*r+5*r+3 := by rw [← rk]; ring
  have equal : d+1=2*r*r+5*r := by omega
  have pos : 3 ≤ r := by dsimp only [r]; omega
  have jd : 0 < d := by omega
  have paid : ∀ n : ℕ, 0 < n → n ≤ d → (n:K) ≠ 0 := fun n n₀ nd => units n n₀ (by omega)
  have endUnit : ((d+1:ℕ):K) ≠ 0 := units _ (by omega) (by omega)
  have wideUnits : (∀ n : ℕ, 0 < n → n ≤ 2*(2*r*r+5*r-1) → (n:K) ≠ 0) := by
    rw [← equal,Nat.add_sub_cancel]
    exact units
  have remaining : Q.RemainingTwoSlackCases :=
    Q.two_slack_remaining_allocations anchor origin paid endUnit top tri pos equal.ge (Or.inl wideUnits)
  exact last Q pos equal anchor origin units top tri remaining

/-- The second layer keeps its two native early credits; all layers
from the third use the exact two-slack threshold. -/
@[expose] def dirkTwoSlackRankThreshold (k : ℕ) : ℕ :=
  if k=2 then 8 else if 3 ≤ k then 2*k*k+k-3 else wordRankThreshold 0 k

@[expose] def dirkTwoSlackWordCharge (m j : ℕ) : ℕ :=
  dirkGradeSixScheduledWordCharge dirkTwoSlackRankThreshold m j

private theorem dirkTwoSlack_initial_shape (m j : ℕ) (hj : j ≤ 7) :
    (∑ k∈Finset.Icc 1 m, (j+1-dirkTwoSlackRankThreshold k)) =
      if m=0 then 0 else j-2 := by
  by_cases empty : m=0
  · simp [empty]
  simp only [empty,ite_false]
  rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩)]
  · change j+1-3=j-2
    omega
  · intro k hk ne
    have pos := (Finset.mem_Icc.mp hk).1
    have ge : 8 ≤ dirkTwoSlackRankThreshold k := by
      by_cases second : k=2
      · subst k
        decide
      · have large : 3 ≤ k := by omega
        rw [dirkTwoSlackRankThreshold,ite_eq_right second,ite_eq_left large]
        have mul := Nat.mul_le_mul (show 6 ≤ 2*k by omega) large
        omega
    exact Nat.sub_eq_zero_of_le (by omega)

private theorem dirk_two_slack_paid_step
    {K : Type u} [Field K] {s p n k : ℕ}
    {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1) → K}
    (ha : A.IsLowerTriangular) (ho : HasACWordOrder p A b)
    (third : k=3 → DirkThirdGain18Rule K) (last : DirkTwoSlackLastExits K)
    (pos : 0 < k) (cut : n+2 ≤ p/2) (act : dirkTwoSlackRankThreshold k ≤ n+2) :
    finrank K (acWordZeroSpace A (n+1))+k ≤ finrank K (acWordZeroSpace A (n+2)) ∧
      finrank K (primitiveBack A b n)+k ≤ finrank K (primitiveBack A b (n+1)) := by
  have ordered : ∀ i j : Fin (s+1), i.val < j.val+0 → A i j=0 := fun i j hij => ha hij
  have allUnits (i : ℕ) (ip : 0 < i) (ib : i ≤ p) : (i:K) ≠ 0 :=
    (ho.hasQuadratureOrder.isUnit ip ib).ne_zero
  by_cases second : k=2
  · subst k
    change 8 ≤ n+2 at act
    exact word_rank_double_gain_of_seven_inputs ha ho (by omega) (by omega)
  by_cases thirdLayer : k=3
  · subst k
    change 18 ≤ n+2 at act
    have rule : ResidualBandRankRule K 17 3 0 := third rfl (fun i ip ib => allUnits i ip (by omega))
    exact ho.two_sided_rank_step_of_band_rule (d:=17) (e:=0) (by decide) ordered (by decide) rule
      (by omega) (by omega) (Or.inl (by omega))
  by_cases high : 4 ≤ k
  · have atLeast : 3 ≤ k := by omega
    rw [dirkTwoSlackRankThreshold,ite_eq_right second,ite_eq_left atLeast] at act
    let d := 2*k*k+k-4
    have product : 0<2*k*k := Nat.mul_pos (Nat.mul_pos (by decide) pos) pos
    have hd : 0 < d := by dsimp only [d]; omega
    have w : d+1=2*k*k+k-3 := by dsimp only [d]; omega
    have grade : d ≤ n+1 := by omega
    have square : 2*d ≤ p := by omega
    have rule : ResidualBandRankRule K d k 0 := by
      intro g P tri origin first top
      let j : Fin d := ⟨0,hd⟩
      have same : j.castSucc=(0 : Fin (d+1)) := Fin.ext rfl
      have e := origin _ (P.clockDefect j)
      change ((j.val+1 : ℕ):K)*P.h 0 j.succ-P.x 0*P.h 0 j.castSucc=0 at e
      rw [first j.succ,first j.castSucc,ite_eq_right (Fin.succ_ne_zero j),ite_eq_left same,
        mul_zero,mul_one,zero_sub,neg_eq_zero] at e
      exact rank_of_two_slack_exact_width P last high w e origin
        (fun i ip ib => allUnits i ip (ib.trans square)) top
        (fun i j h => tri i j (by simpa only [Nat.add_zero] using h))
    exact ho.two_sided_rank_step_of_band_rule (d:=d) (e:=0) (by decide) ordered hd rule
      square (by omega) (Or.inl grade)
  · have one : k=1 := by omega
    subst k
    change 3 ≤ n+2 at act
    exact ho.two_sided_rank_step (d:=2) (e:=0) (by decide) ordered (by decide) (by decide)
      (by omega) (by omega) (Or.inl (by omega))

/-- The actual local two-slack payments, independently of the scheduled
grade-six credit. The backward index is one less than physical grade. -/
theorem dirk_two_slack_rank_step_of_rules
    {K : Type u} [Field K] {s p n k : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
    (ha : A.IsLowerTriangular) (ho : HasACWordOrder p A b)
    (third : k=3 → DirkThirdGain18Rule K) (last : DirkTwoSlackLastExits K)
    (pos : 0 < k) (cut : n+2 ≤ p/2) (act : dirkTwoSlackRankThreshold k ≤ n+2) :
    finrank K (acWordZeroSpace A (n+1))+k ≤ finrank K (acWordZeroSpace A (n+2)) ∧
      finrank K (primitiveBack A b n)+k ≤ finrank K (primitiveBack A b (n+1)) := by
  cases s with
  | zero =>
    have zero := ho.hasQuadratureOrder 0 (by omega : 0 < p)
    simp [dotProduct] at zero
  | succ s => exact dirk_two_slack_paid_step ha ho third last pos cut act

/-- Conditional shared ledger for both actual flags. No unresolved
allocation is asserted here; the two local rules are explicit. -/
theorem dirk_two_sided_stages_field_of_two_slack_rules
    {K : Type u} [Field K] {s p : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
    (ha : A.IsLowerTriangular) (ho : HasACWordOrder p A b) (hp : 12 ≤ p) (m : ℕ)
    (third : DirkThirdGain18Rule K) (last : DirkTwoSlackLastExits K) :
    (p+1)/2+1+dirkTwoSlackWordCharge m (p/2)+dirkTwoSlackWordCharge m ((p-1)/2) ≤ s := by
  cases s with
  | zero =>
    have zero := ho.hasQuadratureOrder 0 (by omega : 0 < p)
    simp [dotProduct] at zero
  | succ s =>
    obtain ⟨front,rear⟩ := dirk_word_grade_three_to_six_and_seven_gains ha ho hp
    exact ho.dirk_two_sided_stages_field_of_grade_six_schedule ha hp m dirkTwoSlackRankThreshold
      (dirkTwoSlack_initial_shape m) front rear (fun _ _ => dirk_two_slack_paid_step ha ho (fun _ => third) last)

/-- With both late allocations paid but the separate third gain
still open, only layer three stays at its unconditional threshold. -/
@[expose] def dirkTwoSlackHighRankThreshold (k : ℕ) : ℕ :=
  if k=3 then wordRankThreshold 0 k else dirkTwoSlackRankThreshold k

@[expose] def dirkTwoSlackHighWordCharge (m j : ℕ) : ℕ :=
  dirkGradeSixScheduledWordCharge dirkTwoSlackHighRankThreshold m j

private theorem dirkTwoSlackHigh_initial_shape (m j : ℕ) (hj : j≤7) :
    (∑ k∈Finset.Icc 1 m, (j+1-dirkTwoSlackHighRankThreshold k)) =
      if m=0 then 0 else j-2 := by
  rw [← dirkTwoSlack_initial_shape m j hj]
  apply Finset.sum_congr rfl
  intro k _
  by_cases layer : k=3
  · subst k
    change j+1-21=j+1-18
    omega
  · rw [dirkTwoSlackHighRankThreshold,ite_eq_right layer]

private theorem dirk_two_slack_high_paid_step
    {K : Type u} [Field K] {s p n k : ℕ}
    {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1) → K}
    (ha : A.IsLowerTriangular) (ho : HasACWordOrder p A b) (last : DirkTwoSlackLastExits K)
    (pos : 0<k) (cut : n+2≤p/2) (act : dirkTwoSlackHighRankThreshold k≤n+2) :
    finrank K (acWordZeroSpace A (n+1))+k≤finrank K (acWordZeroSpace A (n+2)) ∧
    finrank K (primitiveBack A b n)+k≤finrank K (primitiveBack A b (n+1)) := by
  by_cases layer : k=3
  · subst k
    change 21≤n+2 at act
    have ordered : ∀ i j : Fin (s+1), i.val<j.val+0 → A i j=0 := fun i j hij => ha hij
    exact ho.two_sided_rank_step (d := 20) (e := 0) (by decide) ordered (by decide) (by decide)
      (by omega) (by omega) (Or.inl (by omega))
  · rw [dirkTwoSlackHighRankThreshold,ite_eq_right layer] at act
    exact dirk_two_slack_paid_step ha ho (fun eq => (layer eq).elim) last pos cut act

/-- Actual front and rear flag accounting for the high two-slack
thresholds, with grade three still paid at its native grade 21. -/
theorem dirk_two_sided_stages_field_of_two_slack_high
    {K : Type u} [Field K] {s p : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
    (ha : A.IsLowerTriangular) (ho : HasACWordOrder p A b) (hp : 12≤p) (m : ℕ)
    (last : DirkTwoSlackLastExits K) :
    (p+1)/2+1+dirkTwoSlackHighWordCharge m (p/2)+dirkTwoSlackHighWordCharge m ((p-1)/2)≤s := by
  cases s with
  | zero =>
    have zero := ho.hasQuadratureOrder 0 (by omega : 0<p)
    simp [dotProduct] at zero
  | succ s =>
    obtain ⟨front,rear⟩ := dirk_word_grade_three_to_six_and_seven_gains ha ho hp
    exact ho.dirk_two_sided_stages_field_of_grade_six_schedule ha hp m dirkTwoSlackHighRankThreshold
      (dirkTwoSlackHigh_initial_shape m) front rear (fun _ _ => dirk_two_slack_high_paid_step ha ho last)

/-- Exact independent ledger arithmetic with the third layer kept
at its unconditional activation. -/
theorem dirk_two_slack_high_word_charge_order256 :
    dirkTwoSlackHighWordCharge 7 128=611 ∧ dirkTwoSlackHighWordCharge 7 127=604 ∧
      129+dirkTwoSlackHighWordCharge 7 128+dirkTwoSlackHighWordCharge 7 127=1344 := by decide

/-- The exact arithmetic that the two remaining rules would pay. -/
theorem dirk_two_slack_word_charge_order256 :
    dirkTwoSlackWordCharge 7 128=614 ∧ dirkTwoSlackWordCharge 7 127=607 ∧
      129+dirkTwoSlackWordCharge 7 128+dirkTwoSlackWordCharge 7 127=1350 := by decide

/-- A ring-valued conditional count. The missing bank rules must hold
in the residue field; neither rule is supplied by this ledger. -/
theorem dirk_word_order256_stages_of_two_slack_rules
    {R : Type u} [CommRing R] [Nontrivial R] {s : ℕ}
    {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R}
    (ha : A.IsLowerTriangular) (ho : HasACWordOrder 256 A b)
    (third : ∀ (K : Type u) [Field K], DirkThirdGain18Rule K)
    (last : ∀ (K : Type u) [Field K], DirkTwoSlackLastExits K) : 1350 ≤ s := by
  obtain ⟨I,hI⟩ := Ideal.exists_maximal R
  let _ := hI
  let _ := Ideal.Quotient.field I
  let f := Ideal.Quotient.mk I
  have tri : (A.map f).IsLowerTriangular := by
    intro i j lt
    change f (A i j) = 0
    rw [ha lt,map_zero]
  have bound := dirk_two_sided_stages_field_of_two_slack_rules tri (ho.map f) (by decide) 7
    (third (R ⧸ I)) (last (R ⧸ I))
  change 129+dirkTwoSlackWordCharge 7 128+dirkTwoSlackWordCharge 7 127 ≤ s at bound
  rwa [dirk_two_slack_word_charge_order256.2.2] at bound

end RKResearch.Certified.Graded.Chronological
