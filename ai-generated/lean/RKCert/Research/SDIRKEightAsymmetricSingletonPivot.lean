module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Degree.Units
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring.Basic

/-! Degree/coprimality gate for the two actual rear singleton pivots. -/

@[expose] public section
namespace RKCert.Research.SDIRKEightAsymmetricSingletonPivot
open Polynomial

theorem consecutive_paid_bezout {R : Type*} [CommRing R] (x m : R) :
    (105*x^3-55*m^2*x)*(5*x^3-3*m^2*x) +
       (4*m^2-15*x^2)*(35*x^4-30*m^2*x^2+3*m^4) = 12*m^6 := by
  ring1

theorem lower_support_coprime {R : Type*} [CommRing R] (L Q D N f : Polynomial R)
    (hc : IsCoprime L Q) (hN : D*N = Q-f*L) : IsCoprime L N := by
  obtain ⟨u, v, hv⟩ := hc
  refine ⟨u+v*f, v*D, ?_⟩
  linear_combination hv + v*hN

theorem no_five_four_read_agreement
    {R : Type*} [CommRing R] [IsDomain R]
    (L N F T M : Polynomial R) (s : Fin 5 → R) (z : Fin 4 → R)
    (hs : Function.Injective s) (hz : Function.Injective z)
    (hL : L.natDegree = 4) (hN : N.natDegree ≤ 3)
    (hF : F.natDegree ≤ 2) (hT : T.natDegree ≤ 2) (hM : M.natDegree ≤ 1)
    (hc : IsCoprime L N)
    (hLs : ∀ i, L.eval (s i) = F.eval (s i) * T.eval (s i))
    (hNz : ∀ i, N.eval (z i) = M.eval (z i) * T.eval (z i)) :
    False := by
  have hFT : (F*T).natDegree ≤ 4 := natDegree_mul_le_of_le hF hT
  have hMT : (M*T).natDegree ≤ 3 := natDegree_mul_le_of_le hM hT
  have h1 : L = F*T := eq_of_natDegree_lt_card_of_eval_eq L (F*T) hs
    (fun i => by simpa only [eval_mul] using hLs i)
    (by simpa only [Fintype.card_fin] using Nat.lt_succ_of_le (max_le hL.le hFT))
  have h2 : N = M*T := eq_of_natDegree_lt_card_of_eval_eq N (M*T) hz
    (fun i => by simpa only [eval_mul] using hNz i)
    (by simpa only [Fintype.card_fin] using Nat.lt_succ_of_le (max_le hN hMT))
  have hTL : T ∣ L := ⟨F, by simpa only [mul_comm] using h1⟩
  have hTN : T ∣ N := ⟨M, by simpa only [mul_comm] using h2⟩
  have hTd : T.natDegree = 0 := natDegree_eq_zero_of_isUnit (hc.isUnit_of_dvd' hTL hTN)
  have hlow : L.natDegree ≤ 2 := by
    rw [h1]
    exact natDegree_mul_le_of_le hF hTd.le
  omega

end RKCert.Research.SDIRKEightAsymmetricSingletonPivot

#print axioms RKCert.Research.SDIRKEightAsymmetricSingletonPivot.consecutive_paid_bezout
#print axioms RKCert.Research.SDIRKEightAsymmetricSingletonPivot.lower_support_coprime
#print axioms RKCert.Research.SDIRKEightAsymmetricSingletonPivot.no_five_four_read_agreement
