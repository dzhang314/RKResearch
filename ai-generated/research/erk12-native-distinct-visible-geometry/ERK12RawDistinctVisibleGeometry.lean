module
public import ERK12RawDistinctReciprocalCuts

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.ProtectedPools

open RKResearch ERK11PaidPrefix ERK11BudgetFive
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

theorem raw_reciprocal_two_zero_implies_geometric {s L : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b v : Fin s→K} (top : tap A b L v≠0)
    (recZero : reciprocalTwo A b v L=0) :
    (tap A b (L-1) v)^2=tap A b (L-2) v*tap A b L v := by
  let t := tap A b L v
  let p := tap A b (L-1) v
  let q := tap A b (L-2) v
  let a := topRatio A b v L
  have aP : a*t=p := div_mul_cancel₀ _ top
  have rQ : reciprocalTwo A b v L*t=a*p-q := div_mul_cancel₀ _ top
  rw [recZero,zero_mul] at rQ
  change p^2=q*t
  calc
    p^2=(a*p)*t := by rw [mul_comm a p,mul_assoc,aP,pow_two]
    _=q*t := by rw [sub_eq_zero.mp rQ.symm]

/-- In the remaining distinct-active chart the second nonzero
gap alone pays the budget-five geometric relation. No hY row
or equal-adjacency treatment is needed here. -/
theorem raw_distinct_protected_five_geometric
    {A : Matrix (Fin 6) (Fin 6) K} {b y h v : Fin 6→K}
    (strict : ∀ i j,i≤j→A i j=0) (top : tap A b 5 v≠0)
    (pen : h 4≠0) (last : h 5=0) (gap : y 1≠y 2)
    (comm : ∀ j q,j+q+2≤5 → tap A b q (rawDiagonalCommutator A y (η A v j))=0)
    (hEarly : ∀ j ≤ 3,row h (η A v j)=0)
    (hComm : ∀ j ≤ 1,row h (rawDiagonalCommutator A y (η A v j))=0) :
    (tap A b 4 v)^2=tap A b 3 v*tap A b 5 v := by
  have rz : reciprocalTwo A b v 5=0 :=
    raw_distinct_protected_five_r2 (A:=A) (b:=b) (y:=y) (h:=h) (v:=v)
      strict top pen last gap comm hEarly hComm
  exact raw_reciprocal_two_zero_implies_geometric (A:=A) (b:=b) (v:=v) (L:=5) top rz

/-- The analogue for the five-slot distinct tail starts at its
very first nonzero gap. One true h-commutator read suffices. -/
theorem raw_distinct_protected_four_geometric
    {A : Matrix (Fin 5) (Fin 5) K} {b y h v : Fin 5→K}
    (strict : ∀ i j,i≤j→A i j=0) (top : tap A b 4 v≠0)
    (pen : h 3≠0) (last : h 4=0) (gap : y 0≠y 1)
    (comm : ∀ q ≤ 2,tap A b q (rawDiagonalCommutator A y (η A v 0))=0)
    (hEarly : ∀ j ≤ 2,row h (η A v j)=0)
    (hComm : row h (rawDiagonalCommutator A y (η A v 0))=0) :
    (tap A b 3 v)^2=tap A b 2 v*tap A b 4 v := by
  have rz : reciprocalTwo A b v 4=0 :=
    raw_distinct_protected_four_r2 (A:=A) (b:=b) (y:=y) (h:=h) (v:=v)
      strict top pen last gap comm hEarly hComm
  exact raw_reciprocal_two_zero_implies_geometric (A:=A) (b:=b) (v:=v) (L:=4) top rz

#print axioms raw_distinct_protected_five_geometric
#print axioms raw_distinct_protected_four_geometric

end
end RKResearch.Certified.Graded.ERK12.ProtectedPools
end
