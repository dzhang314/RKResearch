module
public import ERK12WidthEighteenDistinctIncoming
public import ERK12WidthEighteenRanks

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- If all actual F6 is raw, every living original row integrates
all six ordinary scalar monomials exactly, with literal original
causality and the displayed denominators cleared. -/
theorem entirely_raw_living_monomial_exact
    (raw : zeroSpace A 6≤ghostSpace b) {i : Fin 18}
    (live : b i≠0) {d : ℕ} (degree : d≤5) :
    ((d+1:ℕ):K)*mat A (fun j=>(nodes A j)^d) i=(nodes A i)^(d+1) := by
  have h := raw (zeroSpace_mono A (show d+1≤6 from by omega) (monomialStageDefect_mem A d))
  have rel := (mul_eq_zero.mp (mem_ghostSpace.mp h i)).resolve_left live
  change ((d+1:ℕ):K)*mat A (fun j=>(nodes A j)^d) i-(nodes A i)^(d+1)=0 at rel
  exact sub_eq_zero.mp rel

/-- A first chronologically nonzero original clock cannot be
living in the entirely raw chart: it has no earlier nonzero donor
for its genuine quadratic primitive. -/
theorem entirely_raw_first_nonzero_clock_is_ghost
    (strict : ∀ i j,i≤j → A i j=0) (raw : zeroSpace A 6≤ghostSpace b)
    {i : Fin 18} (nonzero : nodes A i≠0) (early : ∀ j < i,nodes A j=0) :
    b i=0 := by
  by_contra live
  have pre (j : Fin 18) (before : j < i) : (nodes A j)^(1:ℕ)=0 := by
    rw [pow_one,early j before]
  have z := causal_mat strict i _ pre
  have paid := entirely_raw_living_monomial_exact raw live (d:=1) (by decide)
  rw [z,mul_zero] at paid
  exact (pow_ne_zero 2 nonzero) paid.symm

variable [CharZero K]

/-- The actual second physical row is a ghost whenever the
entire true sextic pure space is raw. No later support or reverse
clock identity is part of the premise. -/
theorem actual_entirely_raw_second_physical_ghost
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (raw : zeroSpace A 6≤ghostSpace b) :
    b (1:Fin 18)=0 := by
  apply entirely_raw_first_nonzero_clock_is_ghost strict raw
    (actual_width_eighteen_second_clock_ne_zero strict ho)
  intro j before
  rw [(Fin.lt_one_iff j).mp before]
  simp [nodes,Matrix.mulVec,dotProduct,fun k=>strict 0 k (Fin.zero_le k)]

#print axioms entirely_raw_living_monomial_exact
#print axioms entirely_raw_first_nonzero_clock_is_ghost
#print axioms actual_entirely_raw_second_physical_ghost

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
