module
public import ERK12RawProtectedFiveHReads

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.ProtectedPools

open RKResearch ERK11PaidPrefix ERK11BudgetFive
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem rawPhysicalClock_bounded {s : ℕ} (y : Fin s→K) (i : Fin s) :
    rawPhysicalClock y i.val=y i := by
  rw [rawPhysicalClock,dite_eq_left i.isLt]

/-- Only the genuine second unequal gap is needed at budget five. -/
theorem raw_distinct_protected_five_r2
    {A : Matrix (Fin 6) (Fin 6) K} {b y h v : Fin 6→K}
    (strict : ∀ i j,i≤j→A i j=0) (top : tap A b 5 v≠0)
    (pen : h 4≠0) (last : h 5=0) (gap : y 1≠y 2)
    (comm : ∀ j q,j+q+2≤5 → tap A b q (rawDiagonalCommutator A y (η A v j))=0)
    (hEarly : ∀ j ≤ 3,row h (η A v j)=0)
    (hComm : ∀ j ≤ 1,row h (rawDiagonalCommutator A y (η A v j))=0) :
    reciprocalTwo A b v 5=0 := by
  have liveH : row h (η A v 4)≠0 :=
    raw_penultimate_h_visible (m:=4) (A:=A) (b:=b) (v:=v) (h:=h) strict top pen last
  have reads := raw_protected_five_h_constraints (A:=A) (b:=b) (y:=y) (h:=h) (v:=v)
    strict top last comm hEarly hComm
  have d := reads.2
  have y1 : rawPhysicalClock y 1=y 1 := rawPhysicalClock_bounded y (1:Fin 6)
  have y2 : rawPhysicalClock y 2=y 2 := rawPhysicalClock_bounded y (2:Fin 6)
  rw [y1,y2] at d
  have prod : reciprocalTwo A b v 5*row h (η A v 4)=0 :=
    (mul_eq_zero.mp d).resolve_left (sub_ne_zero.mpr gap)
  exact (mul_eq_zero.mp prod).resolve_right liveH

/-- One actual h-commutator on the genuine shorter budget suffices
under its first distinct gap. No nonzero earlier b tap is assumed. -/
theorem raw_distinct_protected_four_r2
    {A : Matrix (Fin 5) (Fin 5) K} {b y h v : Fin 5→K}
    (strict : ∀ i j,i≤j→A i j=0) (top : tap A b 4 v≠0)
    (pen : h 3≠0) (last : h 4=0) (gap : y 0≠y 1)
    (comm : ∀ q ≤ 2,tap A b q (rawDiagonalCommutator A y (η A v 0))=0)
    (hEarly : ∀ j ≤ 2,row h (η A v j)=0)
    (hComm : row h (rawDiagonalCommutator A y (η A v 0))=0) :
    reciprocalTwo A b v 4=0 := by
  have HH : row h (η A v 3)≠0 :=
    raw_penultimate_h_visible (m:=3) (A:=A) (b:=b) (v:=v) (h:=h) strict top pen last
  have h0 : LateAt 0 v := fun _ bad=>(Nat.not_lt_zero _ bad).elim
  have H4 : row h (η A v 4)=0 := by
    apply raw_row_late_zero_of_closed (h0.pow strict 4)
    intro i li
    have eq : i=(4:Fin 5) := Fin.ext (by change i.val=4;have :=i.isLt;omega)
    rw [eq,last]
  have c := raw_reciprocal_remainder_linear_read (A:=A) (b:=b) (v:=v) (y:=y) (L:=4)
    strict (by decide) top (row h) 1 0 (by decide) (by decide) comm
    (fun w late=>by rw [late.all_zero (by decide),map_zero]) hComm
  rw [raw_reciprocal_read_expanded] at c
  change (rawPhysicalClock y 0-rawPhysicalClock y 1)*
    (row h (η A v 1)-topRatio A b v 4*row h (η A v 2)+
      reciprocalTwo A b v 4*row h (η A v 3)+reciprocalThree A b v 4*row h (η A v 4))=0 at c
  have y0 : rawPhysicalClock y 0=y 0 := rawPhysicalClock_bounded y (0:Fin 5)
  have y1 : rawPhysicalClock y 1=y 1 := rawPhysicalClock_bounded y (1:Fin 5)
  rw [y0,y1,hEarly 1 (by decide),hEarly 2 (by decide),H4,
    mul_zero,sub_zero,zero_add,mul_zero,add_zero] at c
  have both : reciprocalTwo A b v 4*row h (η A v 3)=0 :=
    (mul_eq_zero.mp c).resolve_left (sub_ne_zero.mpr gap)
  exact (mul_eq_zero.mp both).resolve_right HH

#print axioms raw_distinct_protected_five_r2
#print axioms raw_distinct_protected_four_r2

end
end RKResearch.Certified.Graded.ERK12.ProtectedPools
end
