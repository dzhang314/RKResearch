module

public import RKCert.ReviewedNative.ScaledNodalQuadrature
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! An ordinary quadrature rule with a pure mark can be read at either
clock orientation. The reflected square is still the square of the
given ordinary mark, not a componentwise product of two adjoints. -/
namespace RKResearch.Certified.MarkedQuadrature
open scoped BigOperators
variable {I K : Type*} [Fintype I] [CommRing K]

def moment (w c : I→K) (k : ℕ) := ∑ i,w i*c i^k

def differences (f : ℕ→K) : ℕ→ℕ→K
  | 0,r=>f r
  | k+1,r=>differences f k r-differences f k (r+1)

theorem mixed (w c : I→K) (r k : ℕ) :
    (∑ i,(w i*c i^r)*(1-c i)^k)=differences (moment w c) k r := by
  induction k generalizing r with
  | zero=>simp [differences,moment]
  | succ k ih=>
    rw [differences,←ih r,←ih (r+1),←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [pow_succ]
    ring

theorem reflected (w c : I→K) (k : ℕ) :
    moment w (1-c) k=differences (moment w c) k 0 := by
  simpa only [moment,Pi.sub_apply,Pi.one_apply,pow_zero,mul_one] using mixed w c 0 k

theorem differences_eq {f h : ℕ→K} (k r : ℕ) (same : ∀j,r≤j→j≤r+k→f j=h j) :
    differences f k r=differences h k r := by
  induction k generalizing r with
  | zero=>exact same r (by omega) (by omega)
  | succ k ih=>
    rw [differences,differences,ih r (fun j lo hi=>same j lo (by omega)),
      ih (r+1) (fun j lo hi=>same j (by omega) (by omega))]

theorem differences_zero (k r : ℕ) : differences (fun _ : ℕ=>(0:K)) k r=0 := by
  induction k generalizing r with
  | zero=>rfl
  | succ k ih=>rw [differences,ih,ih,sub_self]

theorem reflected_zero {w c : I→K} {p k : ℕ} (h : ∀j≤p,moment w c j=0) (hk : k≤p) :
    moment w (1-c) k=0 := by
  rw [reflected,differences_eq (h:=fun _=>0) k 0 (fun j _ hi=>h j (by omega)),differences_zero]

theorem weight_reflect (k : ℕ) (hk : k≤7) :
    differences (fun j=>(ScaledNodalQuadrature.weight j:K)) k 0=(ScaledNodalQuadrature.weight k:K) := by
  interval_cases k <;> norm_num [differences,ScaledNodalQuadrature.weight]

/-- Physical quadrature through degree seven, first pure moments
through five, and pure square moments through three. No nonzero
weight, clock separation, or strict graph is part of this predicate. -/
structure Paid (b c q : I→K) : Prop where
  mass : ∀ k≤7,moment (fun i=>840*b i) c k=(ScaledNodalQuadrature.weight k:K)
  marked : ∀ k≤5,moment (b*q) c k=0
  square : ∀ k≤3,moment (b*(q*q)) c k=0

theorem Paid.reflect {b c q : I→K} (h : Paid b c q) : Paid b (1-c) q := by
  refine ⟨?_,fun k hi=>reflected_zero h.marked hi,fun k hi=>reflected_zero h.square hi⟩
  intro k hk
  rw [reflected,differences_eq (h:=fun j=>(ScaledNodalQuadrature.weight j:K)) k 0
    (fun j _ hi=>h.mass j (by omega)),weight_reflect k hk]

end RKResearch.Certified.MarkedQuadrature
