module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.FiveProductClear
open scoped BigOperators
variable {K : Type*} [CommRing K]

def form (m u n x : Fin 5→K) (c : K) (k : ℕ) : K :=
  c*(∏ i,m i)+36*∑ i,x i^k*n i^2*u i*(∏ j∈Finset.univ.erase i,m j)

/-- Multiply a true squared moment by all five **actual** masses.
The conclusion needs no nonzero hypothesis even if a whole summand
vanishes at a colliding variable node. -/
theorem clear_square (m u n b v x : Fin 5→K) (c : K) (k : ℕ)
    (mu : ∀ i,m i=b i*u i) (nv : ∀ i,n i=b i*v i)
    (sq : c+36*∑ i,x i^k*b i*(v i)^2=0) : form m u n x c k=0 := by
  let M:=∏ i,m i
  have e (i) : M*(x i^k*b i*v i^2)=x i^k*n i^2*u i*(∏ j∈Finset.univ.erase i,m j):=by
    have prod:=Finset.mul_prod_erase Finset.univ m (Finset.mem_univ i)
    change m i*(∏ j∈Finset.univ.erase i,m j)=M at prod
    rw [←prod,mu i,nv i]
    ring
  have dot : M*(∑ i,x i^k*b i*v i^2)=∑ i,x i^k*n i^2*u i*(∏ j∈Finset.univ.erase i,m j):=by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _=>e i)
  change c*M+36*_ =0
  rw [←dot]
  linear_combination M*sq

end RKResearch.Certified.FiveProductClear
