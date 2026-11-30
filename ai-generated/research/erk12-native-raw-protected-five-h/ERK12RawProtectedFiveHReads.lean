module
public import ERK12RawProtectedReadBase
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.ProtectedPools

open RKResearch ERK11PaidPrefix ERK11BudgetFive
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 6) (Fin 6) K} {b y h v : Fin 6→K}

theorem raw_h_five_closed {w : Fin 6→K} (endH : h 5=0) (late : LateAt 5 w) : row h w=0 := by
  apply raw_row_late_zero_of_closed late
  intro i lateI
  have eq : i=(5:Fin 6) := by
    apply Fin.ext
    change i.val=5
    have hi := i.isLt
    omega
  rw [eq,endH]

/-- The two true h-reads of the paid commutators have no
unmeasured last-coordinate residual. The first cut may leave
that coordinate, but the actual terminal h value is zero. -/
theorem raw_protected_five_h_constraints
    (strict : ∀ i j,i≤j→A i j=0) (top : tap A b 5 v≠0) (endH : h 5=0)
    (comm : ∀ j q,j+q+2≤5 → tap A b q (rawDiagonalCommutator A y (η A v j))=0)
    (hEarly : ∀ j ≤ 3,row h (η A v j)=0)
    (hComm : ∀ j ≤ 1,row h (rawDiagonalCommutator A y (η A v j))=0) :
    (rawPhysicalClock y 0-rawPhysicalClock y 1)*
      (reciprocalThree A b v 5*row h (η A v 4))=0 ∧
    (rawPhysicalClock y 1-rawPhysicalClock y 2)*
      (reciprocalTwo A b v 5*row h (η A v 4))=0 := by
  have z0 : LateAt 0 v := fun _ bad=>(Nat.not_lt_zero _ bad).elim
  have h5 : row h (η A v 5)=0 := raw_h_five_closed endH (z0.pow strict 5)
  have c₁ := raw_reciprocal_remainder_linear_read (A:=A) (b:=b) (v:=v) (y:=y) (L:=5)
    strict (by decide) top (row h) 1 1 (by decide) (by decide)
    (fun q lim=>comm 0 q (by omega)) (fun _ late=>raw_h_five_closed endH late)
    (hComm 0 (by decide))
  have c₂ := raw_reciprocal_remainder_linear_read (A:=A) (b:=b) (v:=v) (y:=y) (L:=5)
    strict (by decide) top (row h) 2 0 (by decide) (by decide)
    (fun q lim=>comm 1 q (by omega)) (fun _ late=>raw_h_five_closed endH (late.mono (by decide)))
    (hComm 1 (by decide))
  constructor
  · rw [raw_reciprocal_read_expanded] at c₁
    change (rawPhysicalClock y 0-rawPhysicalClock y 1)*
      (row h (η A v 1)-topRatio A b v 5*row h (η A v 2)+
        reciprocalTwo A b v 5*row h (η A v 3)+reciprocalThree A b v 5*row h (η A v 4))=0 at c₁
    rw [hEarly 1 (by decide),hEarly 2 (by decide),hEarly 3 (by decide),
      mul_zero,sub_zero,mul_zero,zero_add,zero_add] at c₁
    exact c₁
  · rw [raw_reciprocal_read_expanded] at c₂
    change (rawPhysicalClock y 1-rawPhysicalClock y 2)*
      (row h (η A v 2)-topRatio A b v 5*row h (η A v 3)+
        reciprocalTwo A b v 5*row h (η A v 4)+reciprocalThree A b v 5*row h (η A v 5))=0 at c₂
    rw [hEarly 2 (by decide),hEarly 3 (by decide),h5,
      mul_zero,sub_zero,zero_add,mul_zero,add_zero] at c₂
    exact c₂

/-- A top-visible localized response cannot have both of its
first nontrivial reciprocal coordinates nonzero. In this form the
read has no hY premise; the pure commutator and exact adjacent
ordinary payment suffice. -/
theorem raw_protected_five_reciprocal_either_zero
    (strict : ∀ i j,i≤j→A i j=0) (top : tap A b 5 v≠0)
    (penH : h 4≠0) (endH : h 5=0)
    (clock : ∀ j q,j+q+1≤5 →
      tap A b q (diag y (η A v j))=((q+1:ℕ):K)*tap A b (q+j+1) v)
    (comm : ∀ j q,j+q+2≤5 → tap A b q (rawDiagonalCommutator A y (η A v j))=0)
    (hEarly : ∀ j ≤ 3,row h (η A v j)=0)
    (hComm : ∀ j ≤ 1,row h (rawDiagonalCommutator A y (η A v j))=0) :
    reciprocalTwo A b v 5=0 ∨ reciprocalThree A b v 5=0 := by
  by_cases second : reciprocalTwo A b v 5=0
  · exact Or.inl second
  by_cases third : reciprocalThree A b v 5=0
  · exact Or.inr third
  have H := raw_penultimate_h_visible (m:=4) strict top penH endH
  obtain ⟨near,far⟩ := raw_protected_five_h_constraints strict top endH comm hEarly hComm
  have e₀ := sub_eq_zero.mp ((mul_eq_zero.mp near).resolve_right (mul_ne_zero third H))
  have e₁ := sub_eq_zero.mp ((mul_eq_zero.mp far).resolve_right (mul_ne_zero second H))
  have l := raw_equal_adjacent_paid (A:=A) (b:=b) (v:=v) (y:=y) (L:=5)
    strict (by decide) clock 0 (by decide) e₀
  have r := raw_equal_adjacent_paid (A:=A) (b:=b) (v:=v) (y:=y) (L:=5)
    strict (by decide) clock 1 (by decide) e₁
  change (5:K)*tap A b 5 v=rawPhysicalClock y 0*tap A b 4 v at l
  change (4:K)*tap A b 5 v=rawPhysicalClock y 1*tap A b 4 v at r
  rw [e₀] at l
  have bad : tap A b 5 v=0 := by linear_combination l-r
  exact (top bad).elim

#print axioms raw_protected_five_h_constraints
#print axioms raw_protected_five_reciprocal_either_zero

end
end RKResearch.Certified.Graded.ERK12.ProtectedPools
end
