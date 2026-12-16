module

public import RKCert.ReviewedNative.SDIRKMovingLoanLift
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Exact ordinary order at every target of the paid moving construction -/

namespace RKResearch.Certified.SDIRKReusableCohorts

open scoped Matrix

/-- The moving prefix reaches the last *earlier* odd order. One
p-row Hilbert-only terminal step certifies exact ordinary order p.
For small targets the donor-free odd bootstrap suffices. -/
def movingExactWidth (p : ℕ) : ℕ :=
  if 200≤p then movingWidth (p/2-100)+p
  else if p%2=0 then (p/2)^2+p else (p/2+1)^2

/-- A genuine strict diagonal-one SDIRK tableau of exact ordinary
order p using a paid finite search box, at the stated concrete width.
The two terminal parities use the same earlier odd moving state.
The failed order-(p+1) condition is the next bush, certified by
the existing exact Hilbert-only terminal theorem. -/
theorem exists_paidExactMoving_on_box_three {K : Type*} [Field K]
    (p : ℕ) (positive : 0<p) (pool : Finset K) (wide : 3*p<pool.card) (paid : (p.factorial : K) ≠ 0) :
    ∃ (A : Matrix (Fin (movingExactWidth p)) (Fin (movingExactWidth p)) K)
      (b : Fin (movingExactWidth p) → K),
      A.IsLowerTriangular ∧ (∀ i, A i i=1) ∧ HasOrder p A b ∧ ¬HasOrder (p+1) A b := by
  classical
  let n := p/2
  let Result (s q : ℕ) := ∃ (A : Matrix (Fin s) (Fin s) K) (b : Fin s → K),
    A.IsLowerTriangular ∧ (∀ i, A i i=1) ∧ HasOrder q A b ∧ ¬HasOrder (q+1) A b
  have poolWide : 3*p<pool.card := by omega
  by_cases moving : 200≤p
  · have enough : 100≤n := by dsimp [n]; omega
    have oldIndex : 99+(n-100)=n-1 := by omega
    obtain ⟨S⟩ := exists_paidMovingState_on_box_three (K:=K) p (n-100) (by rw [oldIndex]; dsimp [n]; omega)
      pool wide paid
    have order : HasOrder (2*(n-1)+1) S.A S.b := by
      rw [← oldIndex]
      exact S.order
    rw [movingExactWidth,ite_eq_left moving]
    by_cases even : p%2=0
    · have ep : 2*n=p := by dsimp [n]; omega
      have oddOrder : HasOrder (2*n-1) S.A S.b := by
        rw [show 2*n-1=2*(n-1)+1 by omega]
        exact order
      have paidEven : ((2*n).factorial : K) ≠ 0 := by rwa [ep]
      have wideEven : 3*(2*n)<pool.card := by rwa [ep]
      have step := exists_paidEvenTerminalOfOdd_tight_on_box (by omega) oddOrder paidEven 1 one_ne_zero
        S.lower S.diagonal pool wideEven
      change Result (movingWidth (n-100)+2*n) (2*n) at step
      rw [ep] at step
      exact step
    · have op : 2*n+1=p := by dsimp [n]; omega
      exact exists_paidExactReflectedFromHilbert_tight_on_box (q:=n-1) (a:=n) (f:=n+1)
        order (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) paid 1 one_ne_zero S.lower S.diagonal pool poolWide
  · rw [movingExactWidth,ite_eq_right moving]
    by_cases even : p%2=0
    · have ep : 2*n=p := by dsimp [n]; omega
      have old : 2*(n-1)+1≤p := by omega
      have paidOld : ((2*(n-1)+1).factorial : K) ≠ 0 := by
        obtain ⟨k,hk⟩ := Nat.factorial_dvd_factorial old
        intro dead
        exact paid (by rw [hk,Nat.cast_mul,dead,zero_mul])
      obtain ⟨A,b,lower,diag,order,_⟩ :=
        exists_paidDiagonalOneOddBootstrap_tight_on_box (n-1) pool (by omega) paidOld
      have oddOrder : HasOrder (2*n-1) A b := by
        rw [show 2*n-1=2*(n-1)+1 by omega]
        exact order
      have paidEven : ((2*n).factorial : K) ≠ 0 := by rwa [ep]
      have wideEven : 3*(2*n)<pool.card := by rwa [ep]
      have step := exists_paidEvenTerminalOfOdd_tight_on_box (by omega) oddOrder paidEven 1 one_ne_zero
        lower diag pool wideEven
      change Result ((n-1+1)^2+2*n) (2*n) at step
      rw [show n-1+1=n by omega,ep] at step
      rw [ite_eq_left even]
      exact step
    · have op : 2*n+1=p := by dsimp [n]; omega
      have paidOdd : ((2*n+1).factorial : K) ≠ 0 := by rwa [op]
      have wideOdd : 3*(2*n+1)<pool.card := by rwa [op]
      rw [ite_eq_right even]
      simpa only [op,show 2*n+2=p+1 by omega] using
        exists_paidDiagonalOneOddBootstrap_tight_on_box n pool wideOdd paidOdd

/-- The previous box interface keeps its original size guard. -/
theorem exists_paidExactMoving_on_box {K : Type*} [Field K]
    (p : ℕ) (positive : 0<p) (pool : Finset K) (wide : 5*p<pool.card) (paid : (p.factorial : K) ≠ 0) :
    ∃ (A : Matrix (Fin (movingExactWidth p)) (Fin (movingExactWidth p)) K)
      (b : Fin (movingExactWidth p) → K),
      A.IsLowerTriangular ∧ (∀ i, A i i=1) ∧ HasOrder p A b ∧ ¬HasOrder (p+1) A b :=
  exists_paidExactMoving_on_box_three p positive pool (by omega) paid

/-- The original finite-field exact construction uses the full-field box. -/
theorem exists_paidExactMoving_on_field {K : Type*} [Field K] [Fintype K]
    (p : ℕ) (positive : 0<p) (wide : 5*p<Fintype.card K) (paid : (p.factorial : K) ≠ 0) :
    ∃ (A : Matrix (Fin (movingExactWidth p)) (Fin (movingExactWidth p)) K)
      (b : Fin (movingExactWidth p) → K),
      A.IsLowerTriangular ∧ (∀ i, A i i=1) ∧ HasOrder p A b ∧ ¬HasOrder (p+1) A b :=
  exists_paidExactMoving_on_box p positive Finset.univ (by simpa only [Finset.card_univ] using wide) paid

end RKResearch.Certified.SDIRKReusableCohorts
