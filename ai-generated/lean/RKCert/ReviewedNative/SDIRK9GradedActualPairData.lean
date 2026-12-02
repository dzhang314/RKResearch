module

public import RKCert.ReviewedNative.SDIRK9GradedActualValues
public import RKCert.ReviewedNative.AtomRealCoordinates
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-! The five pairs used by the dense multiplication arrays are the five
archived simultaneous real quadratics. This equality compares the rational
polynomial coefficients, rather than numerical root values. -/
namespace RKResearch.Certified.SDIRK9Graded

open SDIRK9ActualReal AtomRealCoordinates

def pairIndex : Fin 5→PairIndex := ![.h1,.h2,.h4,.h5,.h6]
def actualBase : Fin 5→Nat := ![1,3,6,8,10]

def coefficientAt (i : Nat) : Coeff := expanded (actualShares i) (basis (actualShares i).index)

set_option maxRecDepth 10000
set_option maxHeartbeats 0

theorem products_match : ∀ i : Fin 5,pairProd (pairIndex i)=coefficientAt (actualSymbols.prod (actualBase i)) := by
  decide +kernel
theorem sums_match : ∀ i : Fin 5,pairSum (pairIndex i)=coefficientAt (actualSymbols.sum (actualBase i)) := by
  decide +kernel

theorem expanded_scalar (q z : ℝ) (i : Nat) : realValue (coefficientAt i) q z=scalar q z i :=
  real_expanded _ _ q z

theorem true_pair_values (q z : ℝ) (i : Fin 5) :
    realValue (pairProd (pairIndex i)) q z=scalar q z (actualSymbols.prod (actualBase i)) ∧
    realValue (pairSum (pairIndex i)) q z=scalar q z (actualSymbols.sum (actualBase i)) := by
  rw [products_match,sums_match,expanded_scalar,expanded_scalar]
  exact ⟨rfl,rfl⟩

end RKResearch.Certified.SDIRK9Graded
