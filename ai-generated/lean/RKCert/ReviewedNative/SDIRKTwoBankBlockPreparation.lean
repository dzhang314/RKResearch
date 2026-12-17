module

public import RKCert.ReviewedNative.SDIRKTwoBankProbeUpgrade
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # The actual two-bank preparation of a retained decoder -/

namespace RKResearch.Certified.SDIRKRetainedDecoder

open TwoDonorDense SDIRKInterpolationLayer
open scoped Matrix

/-- Exact cost of preparing a block with two banks at every added grade. -/
def twoBankProbeWidth (eps B : ℕ) : ℕ := 2*B*(B+eps)

variable {R : Type*} [CommRing R]

private def resizeTableau {n n' : ℕ} (eq : n=n') (C : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n') (Fin n') R :=
  C.submatrix (Fin.cast eq.symm) (Fin.cast eq.symm)

/-- Prefixes compose even when the two physical append widths need to
be reassociated. -/
private theorem closedPrefix_comp_resize {s e f w : ℕ}
    {A : Matrix (Fin s) (Fin s) R} {B : Matrix (Fin (s+e)) (Fin (s+e)) R}
    {C : Matrix (Fin (s+e+f)) (Fin (s+e+f)) R}
    (first : ClosedPrefix A B) (second : ClosedPrefix B C) (size : e+f=w) :
    ClosedPrefix A (resizeTableau ((Nat.add_assoc s e f).trans (congrArg (s+·) size)) C) := by
  subst w
  let g := Fin.cast (Nat.add_assoc s e f).symm
  have old (i : Fin s) : g (i.castAdd (e+f)) = (i.castAdd e).castAdd f := Fin.ext rfl
  constructor
  · intro i j
    change C (g (i.castAdd (e+f))) (g (j.castAdd (e+f))) = A i j
    rw [old, old, second.same, first.same]
  · intro i j
    change C (g (i.castAdd (e+f))) (g (j.natAdd s)) = 0
    rw [old]
    refine Fin.addCases (motive := fun j =>
      C ((i.castAdd e).castAdd f) (g (j.natAdd s)) = 0) ?_ ?_ j
    · intro j
      have cfg : g ((j.castAdd f).natAdd s) = (j.natAdd s).castAdd f := Fin.ext rfl
      rw [cfg, second.same, first.closed]
    · intro j
      have cfg : g ((j.natAdd e).natAdd s) = j.natAdd (s+e) :=
        Fin.ext (Nat.add_assoc s e j.val).symm
      rw [cfg, second.closed]

private theorem resize_decoding_receipt {n n' h h' : ℕ} {γ : R} (size : n=n') (grade : h=h')
    {A : Matrix (Fin n) (Fin n) R} (D : Matrix (Fin h) (Fin n) R)
    (lower : A.IsLowerTriangular) (diag : ∀ i, A i i=γ) (decode : Decodes A D) :
    (resizeTableau size A).IsLowerTriangular ∧
      (∀ i, resizeTableau size A i i=γ) ∧
      ∃ D' : Matrix (Fin h') (Fin n') R, Decodes (resizeTableau size A) D' := by
  subst n'
  subst h'
  have same : resizeTableau rfl A = A := by
    ext i j
    rfl
  rw [same]
  exact ⟨lower,diag,D,decode⟩

/-- An actual positive-deficit decoder upgrade, with its literal
closed prefix and a charged number of new probe rows. -/
def DecoderProbeUpgradeAt (R : Type*) [CommRing R] (γ : R) (slots : ℕ → ℕ) : Prop :=
  ∀ {s p q r : ℕ}, IsUnit (p.factorial : R) →
    r<q+1 → (q+1)+(r+1)≤p →
    ∀ {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R}, HasOrder p A b →
    ∀ D : Matrix (Fin (q+1)) (Fin s) R, Decodes A D →
    A.IsLowerTriangular → (∀ i, A i i=γ) →
    let extra := slots (q+1-r)
    ∃ B : Matrix (Fin (s+extra)) (Fin (s+extra)) R,
      ClosedPrefix A B ∧ B.IsLowerTriangular ∧ (∀ i, B i i=γ) ∧
      ∃ D' : Matrix (Fin (q+2)) (Fin (s+extra)) R, Decodes B D'

/-- An actual positive-deficit decoder upgrade, with its literal
closed prefix and a charged number of new probe rows. -/
def DecoderProbeUpgrade (R : Type*) [CommRing R] (slots : ℕ → ℕ) : Prop :=
  DecoderProbeUpgradeAt R 1 slots

/-- The same paid Hilbert start and actual closed-prefix induction
serve any decoder upgrade with the indicated exact recurrence. -/
theorem paid_blockPreparation_of_upgradeAt {m eps B : ℕ} {γ : R} {slots : ℕ → ℕ} {cost : ℕ → ℕ → ℕ}
    (upgrade : DecoderProbeUpgradeAt R γ slots) (costZero : cost eps 0=0)
    (costStep : ∀ j, cost eps j+slots (2*j+1+eps)=cost eps (j+1))
    (large : 2≤m) (parity : eps≤1) (room : B≤m-1)
    (paid : IsUnit ((oldOrder m eps 0).factorial : R)) :
    BlockPreparationAt R γ m eps B cost := by
  intro s T
  let p := oldOrder m eps 0
  have step (j : ℕ) (within : j≤B) :
      ∃ A' : Matrix (Fin (s+cost eps j)) (Fin (s+cost eps j)) R,
        ClosedPrefix T.A A' ∧ A'.IsLowerTriangular ∧ (∀ i, A' i i=γ) ∧
        ∃ D : Matrix (Fin (depth m eps j)) (Fin (s+cost eps j)) R,
          Decodes A' D := by
    induction j with
    | zero =>
      let q := m-2+eps
      have cap : q+(q+1)≤p := by dsimp [p, q, oldOrder]; omega
      have seed := exists_paid_hilbert_ringDecoder paid cap T.order
      have depth0 : depth m eps 0 = q+1 := by dsimp [depth, q]; omega
      rw [costZero, depth0]
      refine ⟨T.A, ?_, T.lower, T.diagonal, seed⟩
      constructor
      · intro i j
        rfl
      · intro _ j
        exact j.elim0
    | succ j ih =>
      obtain ⟨A',old,lower,diag,D,decode⟩ := ih (by omega)
      let q := depth m eps j-1
      let r := m-2-j
      let h := q+1-r
      have qdim : q+1=depth m eps j := by dsimp [q,depth]; omega
      have nextdim : q+2=depth m eps (j+1) := by dsimp [q,depth]; omega
      have short : r<q+1 := by dsimp [r,q,depth]; omega
      have cap : (q+1)+(r+1)≤p := by dsimp [p,q,r,depth,oldOrder]; omega
      have oldDecoder : ∃ D' : Matrix (Fin (q+1)) (Fin (s+cost eps j)) R,
          Decodes A' D' := by
        rw [qdim]
        exact ⟨D,decode⟩
      obtain ⟨Dq,good⟩ := oldDecoder
      have keep := (old.hasOrder_pad T.b p).mpr T.order
      obtain ⟨C,app,lower',diag',Dq',decode'⟩ := upgrade paid short cap keep Dq good lower diag
      have hcalc : h=2*j+1+eps := by dsimp [h,q,r,depth]; omega
      have size : cost eps j+slots h = cost eps (j+1) := by rw [hcalc, costStep]
      let castSize := (Nat.add_assoc s (cost eps j) (slots h)).trans (congrArg (s+·) size)
      have trunc := resize_decoding_receipt castSize nextdim Dq' lower' diag' decode'
      exact ⟨resizeTableau castSize C,
        closedPrefix_comp_resize old app size, trunc⟩
  exact step B le_rfl

/-- The same paid Hilbert start and actual closed-prefix induction
serve any decoder upgrade with the indicated exact recurrence. -/
theorem paid_blockPreparation_of_upgrade {m eps B : ℕ} {slots : ℕ → ℕ} {cost : ℕ → ℕ → ℕ}
    (upgrade : DecoderProbeUpgrade R slots) (costZero : cost eps 0=0)
    (costStep : ∀ j, cost eps j+slots (2*j+1+eps)=cost eps (j+1))
    (large : 2≤m) (parity : eps≤1) (room : B≤m-1)
    (paid : IsUnit ((oldOrder m eps 0).factorial : R)) :
    BlockPreparation R m eps B cost :=
  BlockPreparation.ofAt (paid_blockPreparation_of_upgradeAt upgrade costZero costStep
    large parity room paid)

/-- Prepare the retained deep decoder from an actual diagonal-one
tableau, with the two-bank count and no scalar rank premise. -/
theorem paid_twoBank_blockPreparation {m eps B : ℕ}
    (large : 2≤m) (parity : eps≤1) (room : B≤m-1)
    (paid : IsUnit ((oldOrder m eps 0).factorial : R)) :
    BlockPreparation R m eps B twoBankProbeWidth := by
  refine paid_blockPreparation_of_upgrade (slots:=fun h => h+h) (cost:=twoBankProbeWidth)
    ?_ (by simp [twoBankProbeWidth]) ?_ large parity room paid
  · intro s p q r paid short cap A b hold D decode lower diag
    obtain ⟨U,closed,lo,di,_,_,D',good⟩ :=
      exists_twoBank_probeUpgrade paid short.le cap hold D decode 1 lower diag
    exact ⟨appendRows A U 1,closed,lo,di,D',good⟩
  · intro j
    unfold twoBankProbeWidth
    ring

/-- The existing greedy train changes only its preparation cost.
Charge the extra two-bank probes against the common final square
root, keeping the existing one-spare stage count intact. -/
theorem twoBank_scheduleWidth_le {eps : ℕ} (parity : eps≤1) (m z : ℕ) (large : 5≤m) :
    scheduleWidth eps m z twoBankProbeWidth ≤
      scheduleWidth eps m z + z*(Nat.sqrt (4*(m+z))+1) := by
  induction z using Nat.strong_induction_on generalizing m
  next z ih =>
    by_cases hz : z=0
    · subst z
      rw [scheduleWidth, scheduleWidth]
      simp
    let B := blockLength m z
    have hB : 0<B := by
      exact lt_min (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) (Nat.pos_of_ne_zero hz)
    have leZ : B≤z := min_le_right _ _
    have localCap : B≤Nat.sqrt (4*m) := by
      change blockLength m z≤_
      rw [blockLength_eq large]
      exact min_le_left _ _
    let K := Nat.sqrt (4*(m+z))+1
    have cap : B+eps≤K := by
      have grew : Nat.sqrt (4*m) ≤ Nat.sqrt (4*(m+z)) := Nat.sqrt_le_sqrt (by omega)
      dsimp [K]
      omega
    have step : blockWidth m eps B twoBankProbeWidth ≤ blockWidth m eps B + B*K := by
      have lift : twoBankProbeWidth eps B ≤ probeWidth eps B + B*K := by
        unfold twoBankProbeWidth probeWidth
        rw [two_mul, add_mul]
        exact Nat.add_le_add (Nat.mul_le_mul_left B (by omega)) (Nat.mul_le_mul_left B cap)
      unfold blockWidth
      omega
    have unroll (cost : ℕ → ℕ → ℕ) :
        scheduleWidth eps m z cost =
          blockWidth m eps B cost + scheduleWidth eps (m+B) (z-B) cost := by
      rw [scheduleWidth, dite_eq_right hz]
    have tail := ih (z-B) (Nat.sub_lt (Nat.pos_of_ne_zero hz) hB) (m+B) (by omega)
    rw [show m+B+(z-B)=m+z by omega] at tail
    have total : B*K+(z-B)*K=z*K := by rw [← Nat.add_mul, Nat.add_sub_of_le leZ]
    rw [unroll twoBankProbeWidth, unroll probeWidth]
    change _ ≤ _ + z*K
    change _ ≤ _ + (z-B)*K at tail
    omega

theorem factorial_paid_of_le {n p : ℕ} (cap : n≤p)
    (paid : IsUnit (p.factorial : R)) : IsUnit (n.factorial : R) :=
  isUnit_of_dvd_unit (map_dvd (Nat.castRingHom R) (Nat.factorial_dvd_factorial cap)) paid

/-- Run the existing retained-decoder train from its paid all-fresh
bootstrap. The sole remaining construction hypothesis is the
actual weighted lift on the scheduled blocks; scalar rank,
physical probe depth, and preparation counts are discharged. -/
theorem executePaidTwoBankSchedule [Nontrivial R] {eps N : ℕ} (parity : eps≤1) (large : 4≤N)
    (paid : IsUnit ((2*N+eps).factorial : R))
    (weighted : ∀ m B, 5≤m → 0<B → B≤Nat.sqrt (4*m) → m+B≤N+1 → LiftProvider R m eps B) :
    ∃ w : ℕ, Nonempty (ExactTableau R (2*N+eps) w) ∧
      w ≤ ((8+eps)*(8+eps+1)/2+1) +
        (∑ j ∈ Finset.range (N-4), (4+j+Nat.sqrt (4*(5+j))+6)) + 2*N +
        (N-4)*(Nat.sqrt (4*(N+1))+1) := by
  let z := N-4
  let boot := (8+eps)*(8+eps+1)/2+1
  have bootPaid : IsUnit ((8+eps).factorial : R) :=
    factorial_paid_of_le (by omega) paid
  obtain ⟨A,b,lower,diag,order,exactOrder⟩ := exists_exactOrder (p:=8+eps) (by omega) bootPaid 1
  have start : ExactTableau R (oldOrder 5 eps 0) boot := by
    rw [show oldOrder 5 eps 0=8+eps by unfold oldOrder; omega]
    exact ⟨A,b,fun _ _ h => lower _ _ h,diag,order,exactOrder⟩
  have providers : ∀ m B, 5≤m → 0<B → B≤Nat.sqrt (4*m) → m+B≤N+1 →
      BlockPreparation R m eps B twoBankProbeWidth ∧ LiftProvider R m eps B := by
    intro m B lowerM pos cap within
    have square : 4*m < m*m := by nlinarith
    have room : B≤m-1 := by have := Nat.sqrt_lt.mpr square; omega
    have oldPaid : IsUnit ((oldOrder m eps 0).factorial : R) :=
      factorial_paid_of_le (by unfold oldOrder; omega) paid
    exact ⟨paid_twoBank_blockPreparation (by omega) parity room oldPaid, weighted m B lowerM pos cap within⟩
  have out := executeSchedule (cost:=twoBankProbeWidth) providers 5 z (by decide) (by dsimp [z]; omega) start
  have last : oldOrder (5+z) eps 0=2*N+eps := by dsimp [oldOrder,z]; omega
  rw [last] at out
  refine ⟨boot+scheduleWidth eps 5 z twoBankProbeWidth,out,?_⟩
  have work := twoBank_scheduleWidth_le parity 5 z (by decide)
  have prior := scheduleWidth_le_charge parity 5 z (by decide)
  have terms : (∑ j ∈ Finset.range z, (5+j-1+Nat.sqrt (4*(5+j))+6)) =
      ∑ j ∈ Finset.range z, (4+j+Nat.sqrt (4*(5+j))+6) := by
    apply Finset.sum_congr rfl
    intro j _
    omega
  rw [terms,show 5+z-1=N by dsimp [z]; omega] at prior
  rw [show 5+z=N+1 by dsimp [z]; omega] at work
  change boot+scheduleWidth eps 5 z twoBankProbeWidth ≤
    boot + (∑ j ∈ Finset.range z, (4+j+Nat.sqrt (4*(5+j))+6)) + 2*N +
      z*(Nat.sqrt (4*(N+1))+1)
  omega

theorem twice_affine_head_sum (z : ℕ) :
    2*(∑ j ∈ Finset.range z, (4+j)) = z*(z+7) := by
  induction z with
  | zero => simp
  | succ z ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    ring

private theorem twoBankLeading_of_budget {eps N w : ℕ} (parity : eps≤1) (large : 4≤N)
    (budget : w ≤ ((8+eps)*(8+eps+1)/2+1) +
      (∑ j ∈ Finset.range (N-4), (4+j+Nat.sqrt (4*(5+j))+6)) + 2*N +
      (N-4)*(Nat.sqrt (4*(N+1))+1)) :
    let p := 2*N+eps
    8*w ≤ p*p + p*(8*Nat.sqrt (4*(N+1))+82) := by
  let z := N-4
  let K := Nat.sqrt (4*(N+1))
  let base := ∑ j ∈ Finset.range z, (4+j)
  let boot := (8+eps)*(8+eps+1)/2+1
  let p := 2*N+eps
  have join : z+4=N := by dsimp [z]; omega
  have cap : (∑ j ∈ Finset.range z, (4+j+Nat.sqrt (4*(5+j))+6)) ≤ base+z*(K+6) := by
    calc
      _ ≤ ∑ j ∈ Finset.range z, ((4+j)+(K+6)) := by
        apply Finset.sum_le_sum
        intro j hj
        have lt := Finset.mem_range.mp hj
        have mon : Nat.sqrt (4*(5+j)) ≤ K := Nat.sqrt_le_sqrt (by omega)
        omega
      _ = _ := by
        rw [Finset.sum_add_distrib]
        simp [base, Finset.sum_const, Finset.card_range]

  have prep : w ≤ boot+base+z*(2*K+7)+2*N := by
    change w ≤ boot+(∑ j ∈ Finset.range z, (4+j+Nat.sqrt (4*(5+j))+6)) + 2*N + z*(K+1) at budget
    have combine : z*(K+6)+z*(K+1)=z*(2*K+7) := by ring
    omega
  have baseCap : 2*base≤N*N := by
    change 2*(∑ j ∈ Finset.range z, (4+j))≤N*N
    rw [twice_affine_head_sum, ← join]
    nlinarith
  have baseCharge : 8*base≤p*p := by
    calc
      _ = 4*(2*base) := by ring
      _ ≤ 4*(N*N) := Nat.mul_le_mul_left 4 baseCap
      _ = (2*N)*(2*N) := by ring
      _ ≤ p*p := Nat.mul_le_mul (by dsimp [p]; omega) (by dsimp [p]; omega)
  have bootCap : boot≤46 := by
    have cases : eps=0 ∨ eps=1 := by omega
    rcases cases with rfl | rfl <;> decide
  have bootCharge : 8*boot ≤ 46*p := by dsimp [p]; omega
  have trainCharge : 8*(z*(2*K+7)+2*N) ≤ p*(8*K+36) := by
    calc
      _ = (2*z)*(8*K+28)+(2*N)*8 := by ring
      _ ≤ p*(8*K+28)+p*8 := Nat.add_le_add
        (Nat.mul_le_mul_right _ (by dsimp [p]; omega))
        (Nat.mul_le_mul_right _ (by dsimp [p]; omega))
      _ = p*(8*K+36) := by ring
  change 8*w≤p*p+p*(8*K+82)
  calc
    _ ≤ 8*(boot+base+z*(2*K+7)+2*N) := Nat.mul_le_mul_left 8 prep
    _ = 8*base+8*boot+8*(z*(2*K+7)+2*N) := by ring
    _ ≤ p*p+46*p+p*(8*K+36) := Nat.add_le_add (Nat.add_le_add baseCharge bootCharge) trainCharge
    _ = p*p+p*(8*K+82) := by ring

/-- A compact leading estimate for the same weighted-provider client.
The finite root in the error is explicit and only grows as the square
root of the order. -/
theorem executePaidTwoBankLeading [Nontrivial R] {eps N : ℕ} (parity : eps≤1) (large : 4≤N)
    (paid : IsUnit ((2*N+eps).factorial : R))
    (weighted : ∀ m B, 5≤m → 0<B → B≤Nat.sqrt (4*m) → m+B≤N+1 → LiftProvider R m eps B) :
    let p := 2*N+eps
    ∃ w : ℕ, Nonempty (ExactTableau R p w) ∧ 8*w ≤ p*p + p*(8*Nat.sqrt (4*(N+1))+82) := by
  obtain ⟨w,good,bound⟩ := executePaidTwoBankSchedule parity large paid weighted
  exact ⟨w, good, twoBankLeading_of_budget parity large bound⟩

end RKResearch.Certified.SDIRKRetainedDecoder
