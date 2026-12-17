module

public import RKCert.ReviewedNative.SDIRKOneSpareBlockPreparation
public import RKCert.ReviewedNative.PaidLocalizedNewtonTail
public import RKCert.ReviewedNative.NatSqrtCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # The refined diagonal-one paid-ring SDIRK upper -/

namespace RKResearch.Certified.SDIRKRetainedDecoder

open SDIRKInterpolationLayer PaidRingMomentDecoder PaidLocalizedNewtonTail NatSqrtCharge TwoDonorDense
open scoped Matrix

/-- Finite width allowance: the paid staircase at eight or nine,
the original one-spare block sum through p−2, then a literal
all-fresh terminal. This is an upper allowance, not a minimal width. -/
def oneSpareRefinedWidth (N eps : ℕ) : ℕ :=
  let p := 2*N+eps
  (8+eps)*(8+eps+1)/2+1 +
    (∑ j ∈ Finset.range (N-5), (4+j+Nat.sqrt (4*(5+j))+6)) + 2*(N-1) +
    (p+1+(p-(p-1)/2-1))

variable {R : Type*} [CommRing R] [Nontrivial R]

/-- Realize the refined finite sum on the actual one-spare schedule,
with no abstract weighted, rank, or clock assumptions. -/
theorem exists_paidExactOneSpareSumAt {L K : Type*} [CommRing L] [Field K] {N eps : ℕ}
    (verify : L →+* K) (inj : Function.Injective verify) (γ : L) (unit : IsUnit γ)
    (paidL : IsUnit ((2*N+eps).factorial : L)) (G : SDIRKHeadGrid.PaidHeadGrid L (2*N+eps))
    (map : L →+* R) {δ : R} (image : map γ=δ)
    (parity : eps≤1) (large : 5≤N) :
    ∃ s : ℕ, s≤oneSpareRefinedWidth N eps ∧
      ∃ T : ExactTableauAt R δ (2*N+eps) s, scalarMoment T.b (clocks T.A) (2*N+eps)=0 ∧
        ∃ head : Fin (2*N+eps+1) ↪ Fin s, ∀ i, clocks T.A (head i)=map (G.clock i.val) := by
  let p := 2*N+eps
  let _ : Nontrivial L := verify.domain_nontrivial
  have bootPaid : IsUnit ((8+eps).factorial : L) :=
    factorial_paid_of_le (by omega) paidL
  let boot := (8+eps)*(8+eps+1)/2+1
  obtain ⟨A,b,lo,di,order,exactOrder⟩ := exists_exactOrder (p:=8+eps) (by omega) bootPaid γ
  let T : ExactTableauAt L γ (8+eps) boot := ⟨A,b,fun _ _ h => lo _ _ h,di,order,exactOrder⟩
  have providers : ∀ m B, 5≤m → 0<B → B≤Nat.sqrt (4*m) → m+B≤(N-1)+1 →
      BlockPreparationAt L γ m eps B ∧ LiftProviderAt L γ G.clock m eps B := by
    intro m B lower _ cap within
    have thin : Nat.sqrt (4*m)<m := Nat.sqrt_lt.mpr (by nlinarith)
    have oldPaid : IsUnit ((oldOrder m eps 0).factorial : L) :=
      factorial_paid_of_le (by dsimp [p,oldOrder]; omega) paidL
    exact ⟨paid_oneSpare_blockPreparationAt γ (by omega) parity (by omega) oldPaid,
      liftProviderAt verify inj paidL γ unit G lower (by omega) (by omega)⟩
  obtain ⟨s, ⟨old⟩, count⟩ := executeFromEightOrNineAt parity (by omega : 4≤N-1) providers T
  have orderEq : 2*(N-1)+eps=p-2 := by dsimp [p]; omega
  rw [orderEq] at old
  let d := (p-1)/2
  let q := d-1
  have qdim : q+1=d := by dsimp [q,d,p]; omega
  have cap : q+(q+1)≤p-2 := by dsimp [q,d,p]; omega
  have paidOld : IsUnit ((p-2).factorial : L) :=
    factorial_paid_of_le (Nat.sub_le _ _) paidL
  have decoder : ∃ D' : Matrix (Fin d) (Fin s) L, Decodes old.A D' := by
    rw [← qdim]
    exact exists_paid_hilbert_ringDecoder paidOld cap old.order
  obtain ⟨D,decode⟩ := decoder
  let f := p+1+(p-d-1)
  obtain ⟨finish,next,head,clock⟩ :=
    terminalAt verify inj paidL γ unit G map image (by omega) le_rfl old D decode
  refine ⟨s+f, ?_, finish,next,head,clock⟩
  rw [show N-1-4=N-5 by omega] at count
  exact Nat.add_le_add_right count f

/-- Realize the refined finite sum on the actual one-spare schedule,
with no abstract weighted, rank, or clock assumptions. -/
theorem exists_paidExactDiagonalOneOneSpareSumOn {N eps : ℕ}
    (G : SDIRKHeadGrid.PaidHeadGrid (FactorialLocalization (2*N+eps)) (2*N+eps))
    (parity : eps≤1) (large : 5≤N) (paid : IsUnit ((2*N+eps).factorial : R)) :
    ∃ s : ℕ, s≤oneSpareRefinedWidth N eps ∧
      ∃ T : ExactTableau R (2*N+eps) s, ∃ head : Fin (2*N+eps+1) ↪ Fin s,
        ∀ i, clocks T.A (head i)=factorialLocalization_toPaid paid (G.clock i.val) := by
  let p := 2*N+eps
  let map := factorialLocalization_toPaid paid
  obtain ⟨s,bound,T,_,head,clock⟩ := exists_paidExactOneSpareSumAt (rationalMap p) (rationalMap_injective p)
    1 isUnit_one (factorialLocalization_paid p) G map map.map_one parity large
  exact ⟨s,bound,ExactTableau.ofAt T,head,clock⟩

/-- Realize the refined finite sum on the actual one-spare schedule,
with no abstract weighted, rank, or clock assumptions. -/
theorem exists_paidExactDiagonalOneOneSpareSum {N eps : ℕ}
    (parity : eps≤1) (large : 5≤N) (paid : IsUnit ((2*N+eps).factorial : R)) :
    ∃ s : ℕ, Nonempty (ExactTableau R (2*N+eps) s) ∧ s≤oneSpareRefinedWidth N eps := by
  obtain ⟨s,budget,T,_⟩ := exists_paidExactDiagonalOneOneSpareSumOn
    (SDIRKHeadGrid.ordinary (factorialLocalization_paid (2*N+eps))) parity large paid
  exact ⟨s,⟨T⟩,budget⟩

/-- The same exact one-spare upper with actual centered output head rows.
All weighted block lifts use the centered family in birth order; the
final head explicitly has these clocks after arbitrary paid base change.
This certifies order, lifting, and width, not an analytic norm estimate. -/
theorem exists_paidExactDiagonalOneOneSpareCentered {N eps : ℕ}
    (parity : eps≤1) (large : 5≤N) (paid : IsUnit ((2*N+eps).factorial : R)) :
    ∃ s : ℕ, s≤oneSpareRefinedWidth N eps ∧
      ∃ T : ExactTableau R (2*N+eps) s, ∃ head : Fin (2*N+eps+1) ↪ Fin s,
        ∀ i, clocks T.A (head i)=SDIRKHeadGrid.centeredClock i.val := by
  let p := 2*N+eps
  let G := SDIRKHeadGrid.centered (factorialLocalization_paid p) (by dsimp [p]; omega)
  obtain ⟨s,budget,T,head,clock⟩ := exists_paidExactDiagonalOneOneSpareSumOn G parity large paid
  refine ⟨s,budget,T,head,fun i => (clock i).trans ?_⟩
  exact SDIRKHeadGrid.centeredClock_map (factorialLocalization_toPaid paid) i.val

/-- Bound the exact finite sum using only an integer square-root
estimate. The coefficient in this inequality is an upper estimate,
not an asserted matching second term. -/
theorem oneSpareRefinedWidth_bound {N eps : ℕ} (parity : eps≤1) (large : 5≤N) :
    let p := 2*N+eps
    24*oneSpareRefinedWidth N eps ≤ 3*p*p+32*N*(Nat.sqrt N+1)+264*p := by
  let p := 2*N+eps
  let z := N-5
  let boot := (8+eps)*(8+eps+1)/2+1
  let f := p+1+(p-(p-1)/2-1)
  let base := ∑ j ∈ Finset.range z, (4+j)
  have bootCap : boot≤46 := by
    have cases : eps=0 ∨ eps=1 := by omega
    rcases cases with rfl|rfl <;> decide
  have freshCap : f≤2*p+1 := by dsimp [f]; omega
  have expand : (∑ j ∈ Finset.range z, (4+j+Nat.sqrt (4*(5+j))+6)) =
      base+(∑ j ∈ Finset.range z, Nat.sqrt (4*(5+j)))+6*z := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp [base, Finset.sum_const, Finset.card_range, Nat.mul_comm 6]
  have inv := sqrtCharge_slice_le (s:=5) (n:=z) (N:=N) (by dsimp [z]; omega)
  have overhead : boot+6*z+2*(N-1)+f≤11*p := by
    have zCap : z≤N := Nat.sub_le _ _
    dsimp [p] at freshCap ⊢
    omega
  have sumBound : oneSpareRefinedWidth N eps≤base+sqrtCharge N+11*p := by
    change boot+(∑ j ∈ Finset.range z, (4+j+Nat.sqrt (4*(5+j))+6))+2*(N-1)+f≤_
    rw [expand]
    omega
  have join : z+5=N := by dsimp [z]; omega
  have baseBound : 2*base≤N*N := by
    change 2*(∑ j ∈ Finset.range z, (4+j))≤N*N
    rw [twice_affine_head_sum, ← join]
    nlinarith
  have baseCharge : 24*base≤3*p*p := by
    have twice : 2*N≤p := by dsimp [p]; omega
    calc
      _ = 12*(2*base) := by ring
      _ ≤ 12*(N*N) := Nat.mul_le_mul_left _ baseBound
      _ = 3*((2*N)*(2*N)) := by ring
      _ ≤ 3*(p*p) := Nat.mul_le_mul_left _ (Nat.mul_le_mul twice twice)
      _ = _ := by ring
  have curve : 24*sqrtCharge N≤32*N*(Nat.sqrt N+1) := by
    calc
      _ = 8*(3*sqrtCharge N) := by ring
      _ ≤ 8*(4*N*(Nat.sqrt N+1)) := Nat.mul_le_mul_left _ (three_mul_sqrtCharge_le N)
      _ = _ := by ring
  change 24*oneSpareRefinedWidth N eps ≤ 3*p*p+32*N*(Nat.sqrt N+1)+264*p
  calc
    _ ≤ 24*(base+sqrtCharge N+11*p) := Nat.mul_le_mul_left _ sumBound
    _ = 24*base+24*sqrtCharge N+264*p := by ring
    _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add baseCharge curve) _

/-- The finite width allowance implies the all-order integer
estimate, with the same generic small-order staircase. -/
theorem exists_paidExactOneSpareBoundAt {δ : R} {p : ℕ} (positive : 0<p)
    (paid : IsUnit (p.factorial : R))
    (build : ∀ {N eps : ℕ}, eps≤1 → 5≤N → IsUnit ((2*N+eps).factorial : R) →
      ∃ s, Nonempty (ExactTableauAt R δ (2*N+eps) s) ∧ s≤oneSpareRefinedWidth N eps) :
    let N := p/2
    ∃ s : ℕ, Nonempty (ExactTableauAt R δ p s) ∧
      24*s≤3*p*p + 32*N*(Nat.sqrt N+1) + 264*p := by
  let N := p/2
  by_cases large : 10≤p
  · let eps := p%2
    have parity : eps≤1 := by dsimp [eps]; omega
    have range : 5≤N := by dsimp [N]; omega
    have form : 2*N+eps=p := by dsimp [N,eps]; omega
    have pay : IsUnit ((2*N+eps).factorial : R) := by rwa [form]
    obtain ⟨s,good,cap⟩ := build parity range pay
    have bound := (Nat.mul_le_mul_left 24 cap).trans (oneSpareRefinedWidth_bound parity range)
    rw [form] at good bound
    exact ⟨s,good,bound⟩
  · obtain ⟨A,b,lo,di,hold,exactOrder⟩ := exists_exactOrder positive paid δ
    refine ⟨p*(p+1)/2+1,⟨⟨A,b,fun _ _ h => lo _ _ h,di,hold,exactOrder⟩⟩,?_⟩
    have raw : p*(p+1)≤10*p :=
      (Nat.mul_le_mul_left p (by omega : p+1≤10)).trans_eq (by ring)
    have half := Nat.div_mul_le_self (p*(p+1)) 2
    have budget : 24*(p*(p+1)/2+1)≤264*p := by omega
    exact budget.trans (Nat.le_add_left _ _)

/-- Exact ordinary diagonal-one tableaux over every nonzero paid ring.
With N=⌊p/2⌋ the integer bound implies the one-sided upper
p²/8+(√2/3)p^(3/2)+O(p). It uses the actual one-spare integer bank,
and the terminal next-bush defect survives the final base change. -/
theorem exists_paidExactDiagonalOneOneSpare {p : ℕ} (positive : 0<p)
    (paid : IsUnit (p.factorial : R)) :
    let N := p/2
    ∃ s : ℕ, Nonempty (ExactTableau R p s) ∧
      24*s≤3*p*p + 32*N*(Nat.sqrt N+1) + 264*p := by
  obtain ⟨s,⟨T⟩,bound⟩ := exists_paidExactOneSpareBoundAt (δ:=1) positive paid
    (fun parity large pay => by
      obtain ⟨w,⟨M⟩,count⟩ := exists_paidExactDiagonalOneOneSpareSum parity large pay
      exact ⟨w,⟨M.at⟩,count⟩)
  exact ⟨s,⟨ExactTableau.ofAt T⟩,bound⟩

end RKResearch.Certified.SDIRKRetainedDecoder
