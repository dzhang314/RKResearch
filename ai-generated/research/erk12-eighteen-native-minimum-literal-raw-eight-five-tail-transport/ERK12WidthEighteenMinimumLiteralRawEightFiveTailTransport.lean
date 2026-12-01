module
public import ERK12WidthEighteenMinimumLiteralRawEightFourTailMass
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

abbrev literalRawEightFifthLast18 : Fin 18 := 13

def originalRawEightFourNonunitTail : Finset (Fin 18) :=
  insert literalRawEightFifthLast18 originalRawEightOffTerminalTail

def originalAllowedBlockColumn (A : Matrix (Fin 18) (Fin 18) K)
    (b : Fin 18→K) (x : K) : Fin 18→K :=
  fun i=>if i∈originalAllowedClockPool A b x then 1 else 0

abbrev originalAllowedBlockTap (A : Matrix (Fin 18) (Fin 18) K)
    (b : Fin 18→K) (x : K) : Fin 18→K :=
  mat A (originalAllowedBlockColumn A b x)

theorem original_allowed_block_mass_paired_column (x : K) (w : Fin 18→K) :
    originalAllowedBlockMass A b x w=row w (originalAllowedBlockColumn A b x) := by
  let P := originalAllowedClockPool A b x
  change (∑ i∈P,w i)=row w (fun i=>if i∈P then 1 else 0)
  rw [row_apply,dotProduct]
  calc
    _=∑ i∈P,w i*(if i∈P then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [ite_eq_left hi,mul_one]
    _=_ := by
      apply Finset.sum_subset (Finset.subset_univ P)
      intro i _ absent
      rw [ite_eq_right absent,mul_zero]

theorem original_allowed_block_transpose_mass_eq_tap (x : K) (w : Fin 18→K) :
    originalAllowedBlockMass A b x (mat A.transpose w)=row w (originalAllowedBlockTap A b x) := by
  rw [original_allowed_block_mass_paired_column,row_mat_transpose]

/-- Before the literal earliest allowed coordinate of this block,
the block-indicator forward tap is zero by actual strictness. -/
theorem original_allowed_block_tap_zero_before
    (strict : ∀ i j,i≤j → A i j=0) {x : K} {i : Fin 18}
    (early : ∀ j∈originalAllowedClockPool A b x,i≤j) :
    originalAllowedBlockTap A b x i=0 := by
  classical
  change (∑ j : Fin 18,A i j*(if j∈originalAllowedClockPool A b x then 1 else 0))=0
  apply Finset.sum_eq_zero
  intro j _
  by_cases belongs : j∈originalAllowedClockPool A b x
  · rw [strict _ _ (early j belongs),zero_mul]
  · rw [ite_eq_right belongs,mul_zero]

/-- The entire block must lie in the late four nonterminal slots.
There is no hidden omission of early allowed representatives; the
terminal donor is removed solely by the stated row's terminal zero. -/
theorem original_raw_eight_complete_tail_transpose_mass
    (strict : ∀ i j,i≤j → A i j=0) {x : K}
    (late : originalAllowedClockPool A b x⊆originalRawEightFourNonunitTail)
    (w : Fin 18→K) (term : w (Fin.last 17)=0) :
    originalAllowedBlockMass A b x (mat A.transpose w)=
      originalAllowedBlockTap A b x literalRawEightFourthLast18*w literalRawEightFourthLast18+
      originalAllowedBlockTap A b x literalRawEightThirdLast18*w literalRawEightThirdLast18+
      originalAllowedBlockTap A b x penultimate18*w penultimate18 := by
  classical
  let r := literalRawEightFourthLast18
  let q := literalRawEightThirdLast18
  let p := penultimate18
  let U : Finset (Fin 18) := {r,q,p}
  let v := originalAllowedBlockTap A b x
  have early (j : Fin 18) (hj : j∈originalAllowedClockPool A b x) : 13≤j.val := by
    have hh := late hj
    change j∈({literalRawEightFifthLast18,literalRawEightFourthLast18,
      literalRawEightThirdLast18,penultimate18} : Finset (Fin 18)) at hh
    simp only [Finset.mem_insert,Finset.mem_singleton] at hh
    rcases hh with e|e|e|e <;> (rw [e] <;> decide)
  have outside (i : Fin 18) (_ : i∈Finset.univ) (absent : i∉U) : w i*v i=0 := by
    by_cases endrow : i=Fin.last 17
    · rw [endrow,term,zero_mul]
    have n14 : i.val≠14 := fun e=>absent (by
      have ei : i=r := Fin.ext e
      simp [U,ei])
    have n15 : i.val≠15 := fun e=>absent (by
      have ei : i=q := Fin.ext e
      simp [U,ei])
    have n16 : i.val≠16 := fun e=>absent (by
      have ei : i=p := Fin.ext e
      simp [U,ei])
    have n17 : i.val≠17 := fun e=>endrow (Fin.ext e)
    have e13 : i.val≤13 := by have := i.isLt; omega
    have zero : v i=0 := original_allowed_block_tap_zero_before strict
      (fun j hj=>show i.val≤j.val from e13.trans (early j hj))
    rw [zero,mul_zero]
  rw [original_allowed_block_transpose_mass_eq_tap]
  change (∑ i : Fin 18,w i*v i)=_
  calc
    _=∑ i∈U,w i*v i := (Finset.sum_subset (Finset.subset_univ U) outside).symm
    _=_ := by
      change (∑ i∈({r,q,p} : Finset (Fin 18)),w i*v i)=_
      rw [Finset.sum_insert (by decide : r∉({q,p}:Finset (Fin 18))),
        Finset.sum_pair (by decide : q≠p)]
      change w r*v r+(w q*v q+w p*v p)=v r*w r+v q*w q+v p*w p
      ring

/-- At a block confined to the final three nonunit slots, its
tap at r is also exactly zero. -/
theorem original_raw_eight_fourthlast_tap_zero
    (strict : ∀ i j,i≤j → A i j=0) {x : K}
    (late : originalAllowedClockPool A b x⊆originalRawEightOffTerminalTail) :
    originalAllowedBlockTap A b x literalRawEightFourthLast18=0 := by
  apply original_allowed_block_tap_zero_before strict
  intro j hj
  have hh := late hj
  change j∈({literalRawEightFourthLast18,literalRawEightThirdLast18,penultimate18} :
    Finset (Fin 18)) at hh
  simp only [Finset.mem_insert,Finset.mem_singleton] at hh
  rcases hh with e|e|e <;> (rw [e] <;> decide)

#print axioms original_allowed_block_transpose_mass_eq_tap
#print axioms original_raw_eight_complete_tail_transpose_mass
#print axioms original_raw_eight_fourthlast_tap_zero

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
