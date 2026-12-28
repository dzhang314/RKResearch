module
public import RKCert.ReviewedNative.Chronological.DenseCircuit
@[expose] public section
namespace RKResearch.Certified.Graded.DenseLift
open Polynomial RKResearch FiniteRootedTree Matrix Finset SquareCircuit
open scoped Polynomial FiniteRootedTree Matrix
noncomputable section
/-- Backwards schedule with jumps on the scale n^(3/4), capped to
respect the quadratic Taylor cutoff. -/
def denseJump (n : ℕ) : ℕ := min (n/2+1) (max 1 (Nat.sqrt (n*Nat.sqrt n)))

theorem denseJump_bounds (n : ℕ) (hn : 0<n) :
    1≤denseJump n ∧ denseJump n≤n ∧ n≤2*(n-denseJump n)+2 := by
  unfold denseJump
  omega

/-- Even circuit dimension at most sqrt(n+w)+3, sufficient for the
sharpened local threshold with input degree n+1. -/
def denseDimension (n w : ℕ) : ℕ := 2*((Nat.sqrt (n+w)+3)/2)

theorem denseDimension_budget (n w : ℕ) :
    2≤denseDimension n w ∧ 2∣denseDimension n w ∧
      n+1+w+denseDimension n w≤denseDimension n w*denseDimension n w+2 := by
  let a := Nat.sqrt (n+w)
  let d := denseDimension n w
  have hd : d=2*((a+3)/2) := rfl
  have ha : a+2≤d := by omega
  refine ⟨by omega,⟨(a+3)/2,hd⟩,?_⟩
  have hr : n+w+1≤(a+1)*(a+1) := Nat.succ_le_succ_sqrt _
  have hm := Nat.mul_le_mul (show a+1≤d from by omega) (show a+1≤d-1 from by omega)
  have he : d*(d-1)+d=d*d := by
    rw [Nat.mul_sub_left_distrib,mul_one]
    have := Nat.le_mul_self d
    omega
  change n+1+w+d≤d*d+2
  omega

def denseLiftCost (n r : ℕ) : ℕ :=
  if r≤1 then n else n+(r-1+2*denseDimension n (r-1)-1)*denseDimension n (r-1)

/-- Explicit integer stage budget for every order, without optimization
or hidden constants. -/
def denseCost (n : ℕ) : ℕ :=
  if h : n=0 then 0 else denseCost (n-denseJump n)+denseLiftCost n (denseJump n)
termination_by n
decreasing_by have := denseJump_bounds n (by omega); omega

/-- Abbreviate the existence proposition so induction on integer
budgets does not unfold the coefficient equations. -/
def DenseExistsOver (F : Type*) [Field F] (n s : ℕ) : Prop :=
  ∃ A : Matrix (Fin s) (Fin s) F, ∃ b, ValidDense n A b

theorem DenseExistsOver.cast {F : Type*} [Field F] {n s m t : ℕ} (h : DenseExistsOver F n s) (hn : n=m) (hs : s=t) :
    DenseExistsOver F m t := by subst m; subst t; exact h

set_option maxHeartbeats 1000000 in
theorem exists_validDense_cost_of_provider {F : Type*} [Field F] [CharZero F]
    (provider : FinCircuitProvider F) (n : ℕ) : DenseExistsOver F n (denseCost n) := by
  induction n using Nat.strong_induction_on
  rename_i n ih
  by_cases hn : n=0
  · subst n
    have he : denseCost 0=0 := by rw [denseCost]; simp
    exact DenseExistsOver.cast (show DenseExistsOver F 0 0 from ⟨0,0,validDense_zero⟩) rfl he.symm
  · let r := denseJump n
    let k := n-r
    have hb := denseJump_bounds n (by omega)
    have hr : 1≤r := hb.1
    have hrn : r≤n := hb.2.1
    have hcut : n≤2*k+2 := hb.2.2
    have hkn : k<n := by dsimp [k]; omega
    obtain ⟨A,b,h⟩ := ih k hkn
    have hcost : denseCost n=denseCost k+denseLiftCost n r := by
      conv_lhs => rw [denseCost]
      simp only [hn,dite_false,ite_false] <;> rfl
    by_cases h1 : r≤1
    · have he : k+1=n := by dsimp [k]; omega
      apply DenseExistsOver.cast (validDense_step A b h) he
      rw [hcost,denseLiftCost,if_pos h1,he]
    · let d := denseDimension n (r-1)
      have hd := denseDimension_budget n (r-1)
      have he : n-(k+1)=r-1 := by dsimp [k]; omega
      have hbudget : n+1+(n-(k+1))+d≤d*d+2 := by rw [he]; exact hd.2.2
      have hkn2 : k+2≤n := by omega
      have h' : DenseExistsOver F n (denseCost k+n+(n-(k+1)+2*d-1)*d) :=
        validDense_square_lift_of_provider provider A b h hkn2 hcut hd.1 hd.2.1 hbudget
      apply DenseExistsOver.cast h' rfl
      rw [hcost,denseLiftCost,if_neg h1,he]
      simp only [d,add_assoc]

theorem exists_validDense_cost_ivt {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (ivt : PolynomialIVT F) (n : ℕ) : DenseExistsOver F n (denseCost n) :=
  exists_validDense_cost_of_provider (exists_fin_circuit_ivt ivt) n

def DenseExists (n s : ℕ) : Prop :=
  DenseExistsOver ℝ n s

theorem DenseExists.cast {n s m t : ℕ} (h : DenseExists n s) (hn : n=m) (hs : s=t) :
    DenseExists m t := by subst m; subst t; exact h

theorem exists_validDense_cost (n : ℕ) : DenseExists n (denseCost n) :=
  exists_validDense_cost_ivt real_polynomialIVT n

/-- An ordinary explicit method of every order with the certified
recursive dense-stage budget. -/
theorem exists_erk_denseCost (n : ℕ) :
    ∃ A : Matrix (Fin (denseCost n)) (Fin (denseCost n)) ℝ, ∃ b, ERK A ∧ HasOrder n A b := by
  obtain ⟨A,b,h⟩ := exists_validDense_cost n
  exact ⟨A,fun i=>(b i).eval 1,h.1,denseOrder_hasOrder n A b h.2.1⟩


end
end RKResearch.Certified.Graded.DenseLift
