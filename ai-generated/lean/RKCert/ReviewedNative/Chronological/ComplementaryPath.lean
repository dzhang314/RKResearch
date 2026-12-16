module

public import RKCert.ReviewedNative.ACWordComplementarySum
import RKCert.ReviewedNative.Chronological.WordRankStep
import RKCert.ReviewedNative.NonsingularACWordStageFloor
import Mathlib.Data.Nat.Sqrt
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Replay a fixed mixed complementary schedule, without a grid search -/

namespace RKResearch.Certified.Graded.Chronological

/-- Advance the front, retreat the rear, or pay both sides together. -/
inductive DirkChargeMove where
  | front
  | rear
  | pair

def DirkChargeMove.frontWidth : DirkChargeMove → ℕ
  | .front => 1
  | .rear => 0
  | .pair => 2

def DirkChargeMove.rearWidth : DirkChargeMove → ℕ
  | .front => 0
  | .rear => 1
  | .pair => 2

def dirkPathLayer (j : ℕ) : ℕ := (Nat.sqrt (8*j+1)-1)/4

def DirkChargeMove.credit (z i j : ℕ) : DirkChargeMove → ℕ
  | .front => dirkPathLayer (i+1)
  | .rear => dirkPathLayer j
  | .pair => i+j-z

def dirkPathLayerPaid (j : ℕ) : Bool :=
  let k := dirkPathLayer j
  decide (0 < k ∧ 2*k*k+k ≤ j)

def DirkChargeMove.paid (p z i j : ℕ) : DirkChargeMove → Bool
  | .front => dirkPathLayerPaid (i+1)
  | .rear => dirkPathLayerPaid j
  | .pair => decide (i+(j-2)+max i (j-2)+2 ≤ p ∧ z ≤ i+j)

/-- A fixed path's local arithmetic data, independent of the tableau. -/
structure DirkPathPayment (Move : Type*) where
  frontWidth : Move → ℕ
  rearWidth : Move → ℕ
  credit : Move → ℕ → ℕ → ℕ
  paid : Move → ℕ → ℕ → Bool

/-- Replay a paid schedule to prescribed grade endpoints. No search is needed. -/
def DirkPathPayment.creditTo {Move : Type*} (P : DirkPathPayment Move) (stop : ℕ × ℕ) :
    List Move → ℕ → ℕ → Option ℕ
  | [], i, j => if i = stop.1 ∧ j = stop.2 then some 0 else none
  | m::ms, i, j =>
    if i+P.frontWidth m ≤ stop.1 ∧ stop.2+P.rearWidth m ≤ j ∧ P.paid m i j = true then
      (P.creditTo stop ms (i+P.frontWidth m) (j-P.rearWidth m)).map (fun g => g + P.credit m i j)
    else none

def DirkChargeMove.payment (p z : ℕ) (extra : DirkChargeMove → ℕ → ℕ → Bool) :
    DirkPathPayment DirkChargeMove :=
  ⟨DirkChargeMove.frontWidth, DirkChargeMove.rearWidth, (fun m i j => m.credit z i j),
    fun m i j => extra m i j || m.paid p z i j⟩

/-- Arithmetic replay to prescribed grade endpoints with one extra
admissibility predicate. The paid order stays fixed. -/
def complementaryPathCreditToWith (p z : ℕ) (stop : ℕ × ℕ)
    (extra : DirkChargeMove → ℕ → ℕ → Bool) : List DirkChargeMove → ℕ → ℕ → Option ℕ
  | [], i, j => if i = stop.1 ∧ j = stop.2 then some 0 else none
  | m::ms, i, j =>
    if i+m.frontWidth ≤ stop.1 ∧ stop.2+m.rearWidth ≤ j ∧
        (extra m i j || m.paid p z i j) = true then
      (complementaryPathCreditToWith p z stop extra ms (i+m.frontWidth) (j-m.rearWidth)).map
        (fun g => g + m.credit z i j)
    else none

private theorem ordinary_path_replay_eq (p z : ℕ) (stop : ℕ × ℕ)
    (extra : DirkChargeMove → ℕ → ℕ → Bool) (moves : List DirkChargeMove) (i j : ℕ) :
    complementaryPathCreditToWith p z stop extra moves i j =
      (DirkChargeMove.payment p z extra).creditTo stop moves i j := by
  induction moves generalizing i j with
  | nil => rfl
  | cons m ms ih =>
    simp only [complementaryPathCreditToWith, DirkPathPayment.creditTo, DirkChargeMove.payment, ih]
    rfl

/-- Shared arithmetic replay with one extra admissibility predicate. -/
def complementaryPathCreditWith (p z : ℕ)
    (extra : DirkChargeMove → ℕ → ℕ → Bool) : List DirkChargeMove → ℕ → ℕ → Option ℕ :=
  complementaryPathCreditToWith p z (p/2, 1+p%2) extra

/-- Ordinary payments, stopping both flags at specified grades. -/
def complementaryPathCreditTo (p z : ℕ) (stop : ℕ × ℕ) : List DirkChargeMove → ℕ → ℕ → Option ℕ :=
  complementaryPathCreditToWith p z stop (fun _ _ _ => false)

/-- Replay a proposed path from grade pair (i,j). Reject overspending,
any unpaid move, or an incorrect final grade pair. -/
def complementaryPathCredit (p z : ℕ) : List DirkChargeMove → ℕ → ℕ → Option ℕ :=
  complementaryPathCreditWith p z (fun _ _ _ => false)

/-- A critical pair must have enough larger-side grades to cover the
corresponding off-endpoint clock cap. Zero caps leave both pairs enabled. -/
def endpointPathExtraWith (p z forwardCap reverseCap : ℕ)
    (m : DirkChargeMove) (i j : ℕ) : Bool :=
  match m with
  | .front => false
  | .rear => decide (j = 2)
  | .pair =>
    let r := j-2
    decide (1 ≤ i ∧ 1 ≤ r ∧ z ≤ i+j ∧
      ((r < i ∧ 2*i+r+1 ≤ p ∧ forwardCap ≤ i) ∨
       (i < r ∧ i+2*r+1 ≤ p ∧ reverseCap ≤ r)))

/-- Extra payments available with the two physical endpoint anchors. -/
def endpointPathExtra (p z : ℕ) (m : DirkChargeMove) (i j : ℕ) : Bool :=
  endpointPathExtraWith p z 0 0 m i j

/-- The same arithmetic replay, also accepting the two unequal-grade
endpoint pairs and the last zero-credit rear move. -/
def endpointComplementaryPathCredit (p z : ℕ) : List DirkChargeMove → ℕ → ℕ → Option ℕ :=
  complementaryPathCreditWith p z (endpointPathExtra p z)

/-- Reuse the same path ledger with a clock count for each orientation. -/
def endpointTailComplementaryPathCredit (p z forwardCap reverseCap : ℕ) :
    List DirkChargeMove → ℕ → ℕ → Option ℕ :=
  complementaryPathCreditWith p z (endpointPathExtraWith p z forwardCap reverseCap)

end RKResearch.Certified.Graded.Chronological

namespace RKResearch.Certified.Graded

open Chronological Module
open scoped Matrix

variable {K : Type*} [Field K] {p s z : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}

private noncomputable abbrev F (A : Matrix (Fin s) (Fin s) K) (j : ℕ) := finrank K (acWordZeroSpace A j)
private noncomputable abbrev R (A : Matrix (Fin s) (Fin s) K) (b : Fin s → K) (j : ℕ) :=
  finrank K (reverseWordDefect A b j)

private theorem layer_gain (ho : HasACWordOrder p A b) (ha : A.IsLowerTriangular)
    {j : ℕ} (hj : j ≤ p/2) (pay : dirkPathLayerPaid j = true) :
    F A (j-1) + dirkPathLayer j ≤ F A j ∧ R A b (j-1) + dirkPathLayer j ≤ R A b j := by
  let k := dirkPathLayer j
  have ⟨pos, small⟩ : 0 < k ∧ 2*k*k+k ≤ j := of_decide_eq_true pay
  have big := Nat.mul_le_mul (Nat.mul_le_mul_left 2 pos) pos
  let d := 2*k*k+k-1
  have step := ho.two_sided_rank_step (e:=0) (n:=j-2) (k:=k) (d:=d)
    (by decide) (fun _ _ h => ha (by simpa using h))
    (by unfold d; omega) (by simp only [Nat.sub_zero, Nat.add_zero]; unfold d; omega)
    (by unfold d; omega) (by unfold d; omega) (Or.inl (by unfold d; omega))
  change F A (j-2+1)+k ≤ F A (j-2+2) ∧ R A b (j-2+1)+k ≤ R A b (j-2+2) at step
  rwa [show j-2+1 = j-1 by omega, show j-2+2 = j by omega] at step

private abbrev OrdinaryPairPayment
    (A : Matrix (Fin s) (Fin s) K) (b : Fin s → K) (p z : ℕ) : Prop :=
  ∀ {i r : ℕ}, i+r+max i r+2 ≤ p →
    F A i + R A b r + i+r+2 ≤ F A (i+2) + R A b (r+2) + z

private theorem ordinary_pair_payment_of_zero_sites (ho : HasACWordOrder p A b)
    (ha : A.IsLowerTriangular) (hz : (zeroDiagonalSites A Finset.univ).card ≤ z) :
    OrdinaryPairPayment A b p z := by
  intro i r pay
  exact (ho.complementary_two_grade_step (h:=i) (ℓ:=r) ha pay).trans (Nat.add_le_add_left hz _)

private theorem pair_credit_of_step {debit : ℕ}
    (hz : debit ≤ z) {i j : ℕ}
    (room : 2 ≤ j) (credit : z ≤ i+j)
    (step : F A i + R A b (j-2) + i+(j-2)+2 ≤
      F A (i+2) + R A b (j-2+2) + debit) :
    F A i + R A b (j-2) + (i+j-z) ≤ F A (i+2) + R A b j := by
  rw [show j-2+2 = j by omega] at step
  omega

private theorem move_gain (ho : HasACWordOrder p A b) (ha : A.IsLowerTriangular)
    (ordinary : OrdinaryPairPayment A b p z) {i j : ℕ}
    (high : j ≤ (p-1)/2) (m : DirkChargeMove)
    (fu : i+m.frontWidth ≤ p/2) (rl : 1+p%2+m.rearWidth ≤ j) (paid : m.paid p z i j = true) :
    F A i + R A b (j-m.rearWidth) + m.credit z i j ≤ F A (i+m.frontWidth) + R A b j := by
  cases m with
  | front =>
    have gain := (layer_gain ho ha (j:=i+1) fu paid).1
    simp only [DirkChargeMove.rearWidth, DirkChargeMove.frontWidth, DirkChargeMove.credit,
      Nat.sub_zero]
    rw [show i+1-1 = i by omega] at gain
    omega
  | rear =>
    have gain := (layer_gain ho ha (j:=j) (by omega) paid).2
    simp only [DirkChargeMove.rearWidth, DirkChargeMove.frontWidth, DirkChargeMove.credit,
      Nat.add_zero]
    omega
  | pair =>
    have ⟨pay, credit⟩ : i+(j-2)+max i (j-2)+2 ≤ p ∧ z ≤ i+j := of_decide_eq_true paid
    exact pair_credit_of_step (le_rfl : z ≤ z)
      (by simp only [DirkChargeMove.rearWidth] at rl; omega) credit (ordinary (i:=i) (r:=j-2) pay)

private abbrev EndpointPairStep
    (A : Matrix (Fin s) (Fin s) K) (b : Fin s → K) (i r : ℕ) : Prop :=
  F A i + R A b r + i+r+2 ≤
    F A (i+2) + R A b (r+2) + (zeroDiagonalSites A Finset.univ).card

private theorem endpoint_extra_gain (hz : (zeroDiagonalSites A Finset.univ).card ≤ z)
    {forwardCap reverseCap : ℕ}
    (frontStep : ∀ {i r : ℕ}, 1 ≤ r → r < i → 2*i+r+1 ≤ p → forwardCap ≤ i →
      EndpointPairStep A b i r)
    (rearStep : ∀ {i r : ℕ}, 1 ≤ i → i < r → i+2*r+1 ≤ p → reverseCap ≤ r →
      EndpointPairStep A b i r)
    {i j : ℕ} (m : DirkChargeMove)
    (paid : endpointPathExtraWith p z forwardCap reverseCap m i j = true) :
    F A i + R A b (j-m.rearWidth) + m.credit z i j ≤ F A (i+m.frontWidth) + R A b j := by
  cases m with
  | front => cases paid
  | rear =>
    have j2 : j = 2 := of_decide_eq_true paid
    subst j
    have mono : R A b 1 ≤ R A b 2 :=
      Submodule.finrank_mono (Reverse.adjointFlag_le_succ (Reverse.monomialCredit A b) 0)
    have zero : dirkPathLayer 2 = 0 := by decide +kernel
    simp only [DirkChargeMove.rearWidth, DirkChargeMove.frontWidth, DirkChargeMove.credit,
      Nat.reduceSub, zero, Nat.add_zero]
    exact Nat.add_le_add_left mono _
  | pair =>
    have ⟨hi, hr, credit, direction⟩ : 1 ≤ i ∧ 1 ≤ j-2 ∧ z ≤ i+j ∧
        ((j-2 < i ∧ 2*i+(j-2)+1 ≤ p ∧ forwardCap ≤ i) ∨
         (i < j-2 ∧ i+2*(j-2)+1 ≤ p ∧ reverseCap ≤ j-2)) :=
      of_decide_eq_true paid
    apply pair_credit_of_step hz (by omega) credit
    rcases direction with ⟨less, cost, room⟩ | ⟨less, cost, room⟩
    · exact frontStep hr less cost room
    · exact rearStep hi less cost room

private theorem replay_gain {Move : Type*} (P : DirkPathPayment Move)
    (sound : ∀ {i j : ℕ}, j ≤ (p-1)/2 → ∀ m,
      i+P.frontWidth m ≤ p/2 → 1+p%2+P.rearWidth m ≤ j → P.paid m i j = true →
      F A i + R A b (j-P.rearWidth m) + P.credit m i j ≤ F A (i+P.frontWidth m) + R A b j)
    {stop : ℕ × ℕ} (cap : stop.1 ≤ p/2) (rearLow : 1+p%2 ≤ stop.2)
    (moves : List Move) :
    ∀ {i j g}, j ≤ (p-1)/2 → P.creditTo stop moves i j = some g →
      F A i + R A b stop.2 + g ≤ F A stop.1 + R A b j := by
  induction moves with
  | nil =>
    intro i j g high verify
    unfold DirkPathPayment.creditTo at verify
    split at verify
    · rename_i h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Option.some.injEq] at verify
      rw [← verify, Nat.add_zero]
    · contradiction
  | cons m ms ih =>
    intro i j g high verify
    unfold DirkPathPayment.creditTo at verify
    split at verify
    · rename_i h
      cases hr : P.creditTo stop ms (i+P.frontWidth m) (j-P.rearWidth m) with
      | none => simp [hr] at verify
      | some c =>
        simp only [hr, Option.map_some, Option.some.injEq] at verify
        have next := ih (by omega) hr
        have step := sound high m (h.1.trans cap) ((Nat.add_le_add_right rearLow _).trans h.2.1) h.2.2
        omega
    · contradiction

/-- Any replay whose local payments hold on the actual word flags
pays the same middle and interval budget, including a separate paid tail. -/
theorem HasACWordOrder.dirk_stages_of_local_charge_prefix {Move : Type*}
    (ho : HasACWordOrder p A b) (ha : A.IsLowerTriangular) (hp : 4 ≤ p)
    (P : DirkPathPayment Move)
    (sound : ∀ {i j : ℕ}, j ≤ (p-1)/2 → ∀ m,
      i+P.frontWidth m ≤ p/2 → 1+p%2+P.rearWidth m ≤ j → P.paid m i j = true →
      finrank K (acWordZeroSpace A i) + finrank K (reverseWordDefect A b (j-P.rearWidth m)) + P.credit m i j ≤
        finrank K (acWordZeroSpace A (i+P.frontWidth m)) + finrank K (reverseWordDefect A b j))
    {stop : ℕ × ℕ} {finish : ℕ} (cap : stop.1 ≤ p/2)
    (rear : 1+p%2 ≤ stop.2 ∧ stop.2 ≤ (p-1)/2)
    (tail : finrank K (acWordZeroSpace A stop.1) + finish ≤ finrank K (acWordZeroSpace A (p/2)))
    {moves : List Move} {g : ℕ}
    (verify : P.creditTo stop moves 2 ((p-1)/2) = some g) :
    (p-1)/2+2+(g+finish) ≤ s := by
  have pay := replay_gain P sound cap rear.1 moves le_rfl verify
  change F A stop.1 + finish ≤ F A (p/2) at tail
  have budget := ho.dirk_stage_lower_of_disjoint_charges ha hp ({()} : Finset Unit)
    (fun _ => 2) (fun _ => p/2) (fun _ => stop.2) (fun _ => (p-1)/2) (fun _ => g+finish)
    (fun _ _ => ⟨le_rfl, by omega, le_rfl⟩) (fun _ _ => ⟨rear.1, rear.2, le_rfl⟩)
    (by simp [Set.Pairwise]) (by simp [Set.Pairwise])
    (fun _ _ => by change g+finish ≤ F A (p/2) - F A 2 + (R A b ((p-1)/2) - R A b stop.2); omega)
  simpa using budget

private theorem stages_of_complementary_prefix_with
    (ho : HasACWordOrder p A b) (ha : A.IsLowerTriangular) (hp : 4 ≤ p)
    (ordinary : OrdinaryPairPayment A b p z)
    (extra : DirkChargeMove → ℕ → ℕ → Bool)
    (extraGain : ∀ {i j : ℕ} (m : DirkChargeMove), extra m i j = true →
      F A i + R A b (j-m.rearWidth) + m.credit z i j ≤ F A (i+m.frontWidth) + R A b j)
    {stop : ℕ × ℕ} {finish : ℕ} (cap : stop.1 ≤ p/2)
    (rear : 1+p%2 ≤ stop.2 ∧ stop.2 ≤ (p-1)/2)
    (tail : F A stop.1 + finish ≤ F A (p/2))
    {moves : List DirkChargeMove} {g : ℕ}
    (verify : complementaryPathCreditToWith p z stop extra moves 2 ((p-1)/2) = some g) :
    (p-1)/2+2+(g+finish) ≤ s := by
  rw [ordinary_path_replay_eq] at verify
  refine ho.dirk_stages_of_local_charge_prefix ha hp (DirkChargeMove.payment p z extra) ?_ cap rear tail verify
  intro i j high m fu rl paid
  change (extra m i j || m.paid p z i j) = true at paid
  exact (Bool.or_eq_true_iff.mp paid).elim (extraGain m) (move_gain ho ha ordinary high m fu rl)

private theorem stages_of_complementary_path_with
    (ho : HasACWordOrder p A b) (ha : A.IsLowerTriangular) (hp : 4 ≤ p)
    (ordinary : OrdinaryPairPayment A b p z)
    (extra : DirkChargeMove → ℕ → ℕ → Bool)
    (extraGain : ∀ {i j : ℕ} (m : DirkChargeMove), extra m i j = true →
      F A i + R A b (j-m.rearWidth) + m.credit z i j ≤ F A (i+m.frontWidth) + R A b j)
    {moves : List DirkChargeMove} {g : ℕ}
    (verify : complementaryPathCreditWith p z extra moves 2 ((p-1)/2) = some g) :
    (p-1)/2+2+g ≤ s :=
  stages_of_complementary_prefix_with ho ha hp ordinary extra extraGain
    (stop:=(p/2, 1+p%2)) (finish:=0) le_rfl ⟨le_rfl, by omega⟩
    (by rw [Nat.add_zero]) verify

/-- Any fixed path accepted by the arithmetic checker gives a stage bound.
No optimality claim for the path or algorithm for finding one is needed. -/
theorem HasACWordOrder.dirk_stages_of_complementary_path
    (ho : HasACWordOrder p A b) (ha : A.IsLowerTriangular) (hp : 4 ≤ p)
    (hz : (zeroDiagonalSites A Finset.univ).card ≤ z) {moves : List DirkChargeMove} {g : ℕ}
    (verify : complementaryPathCredit p z moves 2 ((p-1)/2) = some g) :
    (p-1)/2+2+g ≤ s :=
  stages_of_complementary_path_with ho ha hp (ordinary_pair_payment_of_zero_sites ho ha hz)
    (fun _ _ _ => false) (fun _ e => by cases e) verify

/-- Ordinary pairs charge the actual principal-square budget. The
unreplayed forward tail may supply a separate, already paid rank gain. -/
theorem HasACWordOrder.dirk_stages_of_square_complementary_prefix
    (ho : HasACWordOrder p A b) (ha : A.IsLowerTriangular) (hp : 4 ≤ p)
    (budget : ∀ t ≤ s, s ≤ z + volterraCutSquareRank A t)
    {stop : ℕ × ℕ} {finish : ℕ} (cap : stop.1 ≤ p/2)
    (rear : 1+p%2 ≤ stop.2 ∧ stop.2 ≤ (p-1)/2)
    (tail : finrank K (acWordZeroSpace A stop.1) + finish ≤ finrank K (acWordZeroSpace A (p/2)))
    {moves : List DirkChargeMove} {g : ℕ}
    (verify : complementaryPathCreditTo p z stop moves 2 ((p-1)/2) = some g) :
    (p-1)/2+2+(g+finish) ≤ s :=
  stages_of_complementary_prefix_with ho ha hp
    (fun {i r} pay => ho.complementary_two_grade_step_of_square_budget (h:=i) (ℓ:=r) ha pay budget)
    (fun _ _ _ => false) (fun _ e => by cases e) cap rear tail verify

/-- The same ordinary path can charge a supplied uniform budget on the
actual principal square ranks. There is no zero-diagonal count premise. -/
theorem HasACWordOrder.dirk_stages_of_square_complementary_path
    (ho : HasACWordOrder p A b) (ha : A.IsLowerTriangular) (hp : 4 ≤ p)
    (budget : ∀ t ≤ s, s ≤ z + volterraCutSquareRank A t) {moves : List DirkChargeMove} {g : ℕ}
    (verify : complementaryPathCredit p z moves 2 ((p-1)/2) = some g) :
    (p-1)/2+2+g ≤ s :=
  ho.dirk_stages_of_square_complementary_prefix ha hp budget
    (stop:=(p/2, 1+p%2)) (finish:=0) le_rfl ⟨le_rfl, by omega⟩
    (by rw [Nat.add_zero]) verify

/-- A fixed path may also use the two critical endpoint pairs. The
physical hypotheses are only the zero first row and the initial
clock-zero block containing every explicit clock-zero stage. -/
theorem HasACWordOrder.dirk_stages_of_endpoint_complementary_path [NeZero s]
    (ho : HasACWordOrder p A b) (ha : A.IsLowerTriangular) (hp : 4 ≤ p)
    (hz : (zeroDiagonalSites A Finset.univ).card ≤ z)
    (first : ∀ k, A 0 k = 0)
    (block : ∀ k : Fin s, A k k = 0 → nodes A k = 0 → ∀ l, l ≤ k → nodes A l = 0)
    {moves : List DirkChargeMove} {g : ℕ}
    (verify : endpointComplementaryPathCredit p z moves 2 ((p-1)/2) = some g) :
    (p-1)/2+2+g ≤ s :=
  stages_of_complementary_path_with ho ha hp (ordinary_pair_payment_of_zero_sites ho ha hz)
    (endpointPathExtra p z)
    (endpoint_extra_gain (forwardCap:=0) (reverseCap:=0) hz
      (fun positive less pay _ =>
        ho.complementary_two_grade_step_of_zero_first_row ha first positive less pay)
      (fun positive less pay _ =>
        ho.complementary_two_grade_step_of_initial_clock_zero_block ha positive less pay block)) verify

/-- The same replay gives a bound under directional off-endpoint clock
caps. There is no first-row, last-row, or nonzero-weight premise. -/
theorem HasACWordOrder.dirk_stages_of_endpoint_tail_complementary_path
    (ho : HasACWordOrder p A b) (ha : A.IsLowerTriangular) (hp : 4 ≤ p)
    (hz : (zeroDiagonalSites A Finset.univ).card ≤ z) {forwardCap reverseCap : ℕ}
    (forward : ForwardEndpointTailCap A forwardCap) (reverse : ReverseEndpointTailCap A reverseCap)
    {moves : List DirkChargeMove} {g : ℕ}
    (verify : endpointTailComplementaryPathCredit p z forwardCap reverseCap
      moves 2 ((p-1)/2) = some g) :
    (p-1)/2+2+g ≤ s :=
  stages_of_complementary_path_with ho ha hp (ordinary_pair_payment_of_zero_sites ho ha hz)
    (endpointPathExtraWith p z forwardCap reverseCap)
    (endpoint_extra_gain hz
      (fun positive less pay room =>
        ho.complementary_two_grade_step_of_forward_endpoint_tail ha positive less pay
          (fun i explicit clock => (forward i explicit clock).trans room))
      (fun positive less pay room =>
        ho.complementary_two_grade_step_of_reverse_endpoint_tail ha positive less pay
          (fun i explicit clock => (reverse i explicit clock).trans room))) verify

/-- Reuse the endpoint replay as a numerical guard, not a hypothesis on
the tableau's clocks. The minimum reverse grade caps the paid tree size. -/
theorem HasACWordOrder.dirk_stages_of_fork_complementary_path [NeZero s]
    (ho : HasACWordOrder p A b) {q : ℕ} (fork : HasACWordForkOrder q A b)
    (ha : A.IsLowerTriangular) (hp : 4 ≤ p)
    (hz : (zeroDiagonalSites A Finset.univ).card ≤ z) (first : ∀ j, A 0 j = 0)
    {forwardMin reverseMin : ℕ} (forkPay : 2*p ≤ q+3*reverseMin+1)
    {moves : List DirkChargeMove} {g : ℕ}
    (verify : endpointTailComplementaryPathCredit p z forwardMin reverseMin
      moves 2 ((p-1)/2) = some g) :
    (p-1)/2+2+g ≤ s :=
  stages_of_complementary_path_with ho ha hp (ordinary_pair_payment_of_zero_sites ho ha hz)
    (endpointPathExtraWith p z forwardMin reverseMin)
    (endpoint_extra_gain hz
      (fun positive less pay _ =>
        ho.complementary_two_grade_step_of_zero_first_row ha first positive less pay)
      (fun {i r} positive less pay minimum =>
        ho.complementary_two_grade_step_of_reverse_zero_first_row_fork fork ha first positive less
          pay (by omega))) verify

private theorem endpoint_clock_map {R L : Type*} [CommSemiring R] [CommSemiring L]
    {A : Matrix (Fin s) (Fin s) R} (f : R →+* L) (i : Fin s) :
    nodes (A.map f) i = f (nodes A i) := by
  simp [nodes, Matrix.mulVec_apply_eq_sum, map_sum]

/-- An explicit clock-zero stage in a field image cannot be outside the
zero prefix: the unit diagonal or unit clock there would survive. -/
theorem initial_clock_zero_block_map_of_unit_tail {R : Type*} {L : Type*}
    [CommSemiring R] [Field L] {A : Matrix (Fin s) (Fin s) R}
    (f : R →+* L) {cut : ℕ}
    (initial : ∀ i : Fin s, i.val < cut → nodes A i = 0)
    (later : ∀ i : Fin s, cut ≤ i.val → IsUnit (A i i) ∨ IsUnit (nodes A i)) :
    ∀ i : Fin s, (A.map f) i i = 0 → nodes (A.map f) i = 0 →
      ∀ j, j ≤ i → nodes (A.map f) j = 0 := by
  intro i hd hc j hj
  have inside : i.val < cut := lt_of_not_ge fun hi =>
    (later i hi).elim (fun d => (d.map f).ne_zero hd)
      (fun c => (c.map f).ne_zero ((endpoint_clock_map f i).symm.trans hc))
  have le : j.val ≤ i.val := hj
  rw [endpoint_clock_map, initial j (lt_of_le_of_lt le inside), map_zero]

private theorem unit_guarded_endpoint_tail_map {R L : Type*} [CommSemiring R] [Field L]
    {A : Matrix (Fin s) (Fin s) R} (f : R →+* L)
    (r : Fin s → R) (side : Fin s → Fin s → Prop) {cap : ℕ}
    (count : ∀ i, ¬ IsUnit (A i i) → ¬ IsUnit (r i) →
      (endpointTailClockValues r (side i)).card ≤ cap)
    (i : Fin s) (diag : (A.map f) i i = 0) (clock : (f ∘ r) i = 0) :
    (endpointTailClockValues (f ∘ r) (side i)).card ≤ cap :=
  (endpointTailClockValues_card_map_le f (map_zero f) r (side i)).trans
    (count i (fun u => (u.map f).ne_zero diag) (fun u => (u.map f).ne_zero clock))

section Ring

universe u

variable {R : Type u} [CommRing R] [Nontrivial R]
    {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R}

/-- Replay an endpoint path over one residue field. Outside the zero
prefix, a unit diagonal or clock keeps the critical overlap from
appearing there in the field image. -/
theorem HasACWordOrder.dirk_stages_of_endpoint_complementary_path_ring [NeZero s]
    (ho : HasACWordOrder p A b) (ha : A.IsLowerTriangular) (hp : 4 ≤ p)
    (S : Finset (Fin s)) (units : ∀ i ∉ S, IsUnit (A i i)) (hz : S.card ≤ z)
    (first : ∀ k, A 0 k = 0) {cut : ℕ}
    (initial : ∀ i : Fin s, i.val < cut → nodes A i = 0)
    (later : ∀ i : Fin s, cut ≤ i.val → IsUnit (A i i) ∨ IsUnit (nodes A i))
    {moves : List DirkChargeMove} {g : ℕ}
    (verify : endpointComplementaryPathCredit p z moves 2 ((p-1)/2) = some g) :
    (p-1)/2+2+g ≤ s :=
  ho.of_field_images_of_unit_diagonal_off ha S units (fun _ _ f order tri cap =>
    order.dirk_stages_of_endpoint_complementary_path tri hp (cap.trans hz)
      (fun k => by change f (A 0 k) = 0; rw [first, map_zero])
      (initial_clock_zero_block_map_of_unit_tail f initial later) verify)

/-- The directional clock caps survive residue descent. Count only at
stages where both the diagonal and the relevant clock offset are
nonunits; a unit in either position prevents the image crossing. -/
theorem HasACWordOrder.dirk_stages_of_endpoint_tail_complementary_path_ring
    (ho : HasACWordOrder p A b) (ha : A.IsLowerTriangular) (hp : 4 ≤ p)
    (S : Finset (Fin s)) (units : ∀ i ∉ S, IsUnit (A i i)) (hz : S.card ≤ z)
    {forwardCap reverseCap : ℕ}
    (forward : ∀ i : Fin s, ¬ IsUnit (A i i) → ¬ IsUnit (nodes A i - 1) →
      (endpointTailClockValues (reflectedClock A) (i < ·)).card ≤ forwardCap)
    (reverse : ∀ i : Fin s, ¬ IsUnit (A i i) → ¬ IsUnit (nodes A i) →
      (endpointTailClockValues (nodes A) (· < i)).card ≤ reverseCap)
    {moves : List DirkChargeMove} {g : ℕ}
    (verify : endpointTailComplementaryPathCredit p z forwardCap reverseCap
      moves 2 ((p-1)/2) = some g) :
    (p-1)/2+2+g ≤ s := by
  refine ho.of_field_images_of_unit_diagonal_off ha S units (fun _ _ f order tri cap => ?_)
  have direct : nodes (A.map f) = f ∘ nodes A := funext (endpoint_clock_map f)
  have reflected : reflectedClock (A.map f) = f ∘ reflectedClock A := by
    funext i
    simp [reflectedClock, direct]
  refine order.dirk_stages_of_endpoint_tail_complementary_path tri hp (cap.trans hz) ?_ ?_ verify
  · intro i diag clock
    change (endpointTailClockValues (reflectedClock (A.map f)) (i < ·)).card ≤ forwardCap
    rw [reflected]
    refine unit_guarded_endpoint_tail_map f (reflectedClock A) (fun i j => i < j)
      (fun j dj rj => forward j dj (fun u => rj (by simpa [reflectedClock] using u.neg)))
      i diag ?_
    rw [← reflected]
    simp [reflectedClock, clock]
  · intro i diag clock
    change (endpointTailClockValues (nodes (A.map f)) (· < i)).card ≤ reverseCap
    rw [direct]
    exact unit_guarded_endpoint_tail_map f (nodes A) (fun i j => j < i) reverse i diag
      (by rw [← direct]; exact clock)

/-- Descent needs only the square of the first diagonal to vanish.
This follows from a literal zero first row or from cleared C(2). -/
theorem HasACWordOrder.dirk_stages_of_fork_complementary_path_ring [NeZero s]
    (ho : HasACWordOrder p A b) {q : ℕ} (fork : HasACWordForkOrder q A b)
    (ha : A.IsLowerTriangular) (hp : 4 ≤ p)
    (S : Finset (Fin s)) (units : ∀ i ∉ S, IsUnit (A i i)) (hz : S.card ≤ z)
    (anchor : (∀ j, A 0 j = 0) ∨ monomialStageDefect A 1 = 0)
    {forwardMin reverseMin : ℕ} (forkPay : 2*p ≤ q+3*reverseMin+1)
    {moves : List DirkChargeMove} {g : ℕ}
    (verify : endpointTailComplementaryPathCredit p z forwardMin reverseMin
      moves 2 ((p-1)/2) = some g) :
    (p-1)/2+2+g ≤ s := by
  have sq : (A 0 0)^2 = 0 := by
    rcases anchor with first | c2
    · simp [first 0]
    · have pivot (v : Fin s → R) : (A *ᵥ v) 0 = A 0 0 * v 0 :=
        lowerTriangular_mulVec_pivot ha 0 v (fun j hj => (Fin.not_lt_zero j hj).elim)
      have c0 : nodes A 0 = A 0 0 := by
        change (A *ᵥ (1 : Fin s → R)) 0 = _
        rw [pivot, Pi.one_apply, mul_one]
      have eq := congrFun c2 (0 : Fin s)
      change (2 : R) * (A *ᵥ (nodes A)^1) 0 - (nodes A 0)^2 = 0 at eq
      rw [pow_one, pivot, c0] at eq
      simpa only [pow_two, two_mul, add_sub_cancel_right] using eq
  refine ho.of_field_images_of_unit_diagonal_off ha S units (fun _ _ f order tri cap => ?_)
  refine order.dirk_stages_of_fork_complementary_path (fork.map f) tri hp (cap.trans hz)
    ?_ forkPay verify
  intro j
  rcases eq_or_lt_of_le (Fin.zero_le j) with rfl | hj
  · have mapped : (f (A 0 0))^2 = 0 := by rw [← map_pow, sq, map_zero]
    exact sq_eq_zero_iff.mp mapped
  · exact tri hj

end Ring

end RKResearch.Certified.Graded
