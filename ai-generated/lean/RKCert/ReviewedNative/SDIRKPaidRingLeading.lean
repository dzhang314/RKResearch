module

public import RKCert.ReviewedNative.SDIRKTwoBankBlockPreparation
public import RKCert.ReviewedNative.PaidLocalizedNewtonTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # An exact diagonal-one SDIRK leading bound over every paid ring -/

namespace RKResearch.Certified.SDIRKRetainedDecoder

open SDIRKInterpolationLayer PaidRingMomentDecoder PaidLocalizedNewtonTail

variable {R : Type*} [CommRing R] [Nontrivial R]

omit [Nontrivial R] in
private theorem factorial_pay_down {n p : ℕ} (cap : n≤p)
    (paid : IsUnit (p.factorial : R)) : IsUnit (n.factorial : R) :=
  isUnit_of_dvd_unit (map_dvd (Nat.castRingHom R) (Nat.factorial_dvd_factorial cap)) paid

private theorem exists_paidExactDiagonalOneLeading_large {N eps : ℕ}
    (parity : eps≤1) (large : 5≤N) (paid : IsUnit ((2*N+eps).factorial : R)) :
    let p := 2*N+eps
    ∃ s : ℕ, Nonempty (ExactTableau R p s) ∧
      8*s ≤ p*p + p*(8*Nat.sqrt (4*N)+100) := by
  let p := 2*N+eps
  let L := FactorialLocalization p
  let _ : Nontrivial L := (factorialLocalization_toPaid paid).domain_nontrivial
  have paidL : IsUnit (p.factorial : L) := factorialLocalization_paid p
  have oldPaid : IsUnit ((2*(N-1)+eps).factorial : L) :=
    factorial_pay_down (by dsimp [p]; omega) paidL
  have provider : ∀ m B, 5≤m → 0<B → B≤Nat.sqrt (4*m) → m+B≤(N-1)+1 →
      LiftProvider L m eps B := by
    intro m B lower _ cap within
    have thin : Nat.sqrt (4*m)<m := Nat.sqrt_lt.mpr (by nlinarith)
    exact localized_liftProvider lower (by omega) (by dsimp [p]; omega)
  obtain ⟨s, ⟨old⟩, prior⟩ :=
    executePaidTwoBankLeading parity (by omega : 4≤N-1) oldPaid provider
  have orderEq : 2*(N-1)+eps=p-2 := by dsimp [p]; omega
  rw [orderEq] at old
  let d := (p-1)/2
  let q := d-1
  have qdim : q+1=d := by dsimp [q,d,p]; omega
  have cap : q+(q+1)≤p-2 := by dsimp [q,d,p]; omega
  have paidOld : IsUnit ((p-2).factorial : L) := by rwa [← orderEq]
  have decoder : ∃ D' : Matrix (Fin d) (Fin s) L, Decodes old.A D' := by
    rw [← qdim]
    exact exists_paid_hilbert_ringDecoder paidOld cap old.order
  obtain ⟨D,decode⟩ := decoder
  let f := p+1+(p-d-1)
  have finish : Nonempty (ExactTableau R p (s+f)) :=
    localized_terminal paid (by dsimp [p]; omega) le_rfl old D decode
  refine ⟨s+f, finish, ?_⟩
  let K := Nat.sqrt (4*N)
  have bound : 8*s ≤ (p-2)*(p-2)+(p-2)*(8*K+82) := by
    simpa only [orderEq, show (N-1)+1=N by omega, K] using prior
  have keep : 8*s ≤ p*p+p*(8*K+82) :=
    bound.trans (Nat.add_le_add (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _))
      (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
  have tail : 8*f≤17*p := by
    have hp : 10≤p := by dsimp [p]; omega
    dsimp [f]
    omega
  change 8*(s+f)≤p*p+p*(8*K+100)
  calc
    _ = 8*s+8*f := Nat.mul_add _ _ _
    _ ≤ (p*p+p*(8*K+82))+17*p := Nat.add_le_add keep tail
    _ = p*p+p*(8*K+99) := by ring
    _ ≤ p*p+p*(8*K+100) := Nat.add_le_add_left (Nat.mul_le_mul_left p (by omega)) _

/-- For every positive paid order p, there is an exact ordinary
diagonal-one strict SDIRK tableau over the given nonzero commutative
ring. The leading coefficient of the explicit stage upper is 1/8.
The last lift has a literal zero next moment before base change. -/
theorem exists_paidExactDiagonalOneLeading {p : ℕ} (positive : 0<p)
    (paid : IsUnit (p.factorial : R)) :
    ∃ s : ℕ, Nonempty (ExactTableau R p s) ∧
      8*s ≤ p*p + p*(8*Nat.sqrt (4*(p/2))+100) := by
  by_cases large : 10≤p
  · let N := p/2
    let eps := p%2
    have parity : eps≤1 := by dsimp [eps]; omega
    have range : 5≤N := by dsimp [N]; omega
    have form : 2*N+eps=p := by dsimp [N,eps]; omega
    have pay : IsUnit ((2*N+eps).factorial : R) := by rwa [form]
    simpa only [form] using exists_paidExactDiagonalOneLeading_large parity range pay
  · obtain ⟨A,b,lower,diag,hold,exactOrder⟩ := exists_exactOrder positive paid 1
    refine ⟨p*(p+1)/2+1,⟨⟨A,b,fun _ _ h => lower _ _ h,diag,hold,exactOrder⟩⟩,?_⟩
    have raw : p*(p+1)≤10*p :=
      (Nat.mul_le_mul_left p (by omega : p+1≤10)).trans_eq (by ring)
    have half := Nat.div_mul_le_self (p*(p+1)) 2
    have budget : 8*(p*(p+1)/2+1)≤100*p := by omega
    have rest : 100*p≤p*(8*Nat.sqrt (4*(p/2))+100) := by
      rw [Nat.mul_comm 100 p]
      exact Nat.mul_le_mul_left p (by omega)
    omega

end RKResearch.Certified.SDIRKRetainedDecoder
