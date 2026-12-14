module

public import AuditSDIRK8ForkLeaves
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace RKResearch.Certified.SDIRK8ACWordWitness.ForkGate

open scoped BigOperators
variable {R : Type*} [CommRing R]

def vand (S : Fin 5 → R) (A : List (Fin 5)) : R :=
  ((pairs A).map fun jk => S jk.1 - S jk.2).prod

def localSlope (S : Fin 5 → R) (i : Fin 5) : R :=
  ((headExcept i).map fun j => S i - S j).prod

private theorem full_pairs :
    pairs (List.finRange 5) =
      [(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,4), (2,3), (2,4), (3,4)] := by
  decide +kernel

/-- Exactly i earlier differences change orientation. -/
theorem signed_vand (S : Fin 5 → R) (i : Fin 5) :
    ((if i.val % 2 = 0 then 1 else -1 : Int) : R) *
      (localSlope S i * vand S (headExcept i)) = vand S (List.finRange 5) := by
  unfold localSlope vand
  rw [full_pairs]
  obtain rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
    fin_cases i <;> decide +kernel
  · have hJ : headExcept (0 : Fin 5) = [1, 2, 3, 4] := by decide +kernel
    have hP : pairs [1, 2, 3, 4] = [(1,2), (1,3), (1,4), (2,3), (2,4), (3,4)] := by decide +kernel
    have parity : (0 : Fin 5).val % 2 = 0 := by decide +kernel
    rw [hJ, hP, ite_eq_left parity]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    simp only [Int.cast_one, one_mul]
    simp only [mul_left_comm, mul_assoc]
  · have hJ : headExcept (1 : Fin 5) = [0, 2, 3, 4] := by decide +kernel
    have hP : pairs [0, 2, 3, 4] = [(0,2), (0,3), (0,4), (2,3), (2,4), (3,4)] := by decide +kernel
    have parity : (1 : Fin 5).val % 2 ≠ 0 := by decide +kernel
    rw [hJ, hP, ite_eq_right parity]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [← neg_sub (S 0) (S 1)]
    simp only [Int.cast_neg, Int.cast_one, neg_mul, mul_neg, neg_neg, one_mul]
    simp only [mul_left_comm, mul_assoc]
  · have hJ : headExcept (2 : Fin 5) = [0, 1, 3, 4] := by decide +kernel
    have hP : pairs [0, 1, 3, 4] = [(0,1), (0,3), (0,4), (1,3), (1,4), (3,4)] := by decide +kernel
    have parity : (2 : Fin 5).val % 2 = 0 := by decide +kernel
    rw [hJ, hP, ite_eq_left parity]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [← neg_sub (S 0) (S 2),← neg_sub (S 1) (S 2)]
    simp only [Int.cast_one, neg_mul, mul_neg, neg_neg, one_mul]
    simp only [mul_left_comm, mul_assoc]
  · have hJ : headExcept (3 : Fin 5) = [0, 1, 2, 4] := by decide +kernel
    have hP : pairs [0, 1, 2, 4] = [(0,1), (0,2), (0,4), (1,2), (1,4), (2,4)] := by decide +kernel
    have parity : (3 : Fin 5).val % 2 ≠ 0 := by decide +kernel
    rw [hJ, hP, ite_eq_right parity]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [← neg_sub (S 0) (S 3),← neg_sub (S 1) (S 3),← neg_sub (S 2) (S 3)]
    simp only [Int.cast_neg, Int.cast_one, neg_mul, mul_neg, neg_neg, one_mul]
    simp only [mul_left_comm, mul_assoc, mul_comm]
  · have hJ : headExcept (4 : Fin 5) = [0, 1, 2, 3] := by decide +kernel
    have hP : pairs [0, 1, 2, 3] = [(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)] := by decide +kernel
    have parity : (4 : Fin 5).val % 2 = 0 := by decide +kernel
    rw [hJ, hP, ite_eq_left parity]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [← neg_sub (S 0) (S 4),← neg_sub (S 1) (S 4),← neg_sub (S 2) (S 4),← neg_sub (S 3) (S 4)]
    simp only [Int.cast_one, neg_mul, mul_neg, neg_neg, one_mul]
    simp only [mul_left_comm, mul_assoc, mul_comm]

theorem localSlope_eq_finset (S : Fin 5 → R) (i : Fin 5) :
    localSlope S i = ∏ j ∈ Finset.univ.erase i, (S i-S j) := by
  have set : (headExcept i).toFinset = Finset.univ.erase i := by
    fin_cases i <;> decide +kernel
  have nd : (headExcept i).Nodup := by fin_cases i <;> decide +kernel
  rw [localSlope, ← List.prod_toFinset _ nd, set]

theorem clear_sum (S Q f : Fin 5 → R) (z c1 c2 c3 α β : R)
    (point : ∀ i, α * f i * (Q i * localSlope S i) =
      β * ((4*c1+z*(4*c2+3*(z*c3))+c3*S i) *
        (4*c1+z*(4*c2+3*(z*c3))+c3*S i))) :
    (α * (vand S (List.finRange 5) * ((List.finRange 5).map Q).prod)) *
      ((List.finRange 5).map f).sum = β * scalar S Q z c1 c2 c3 := by
  let I := List.finRange 5
  let U (i : Fin 5) := 4*c1+z*(4*c2+3*(z*c3))+c3*S i
  let v (i : Fin 5) := vand S (headExcept i)
  let q (i : Fin 5) := ((headExcept i).map Q).prod
  let ε (i : Fin 5) := ((if i.val % 2 = 0 then 1 else -1 : Int) : R)
  let top := vand S I * (I.map Q).prod
  have split (i : Fin 5) : top = (Q i*localSlope S i)*(ε i*(q i*v i)) := by
    have wt : Q i*q i = (I.map Q).prod := List.prod_map_erase Q (List.mem_finRange i)
    have shape : ε i*(localSlope S i*v i) = vand S I := signed_vand S i
    unfold top
    rw [← wt, ← shape]
    ac_rfl
  have term (i : Fin 5) : (α*top)*f i = β*(ε i*(U i*U i*q i*v i)) := calc
    _ = (α*f i*(Q i*localSlope S i))*(ε i*(q i*v i)) := by rw [split i]; ac_rfl
    _ = _ := by rw [point i]; dsimp only [U]; ac_rfl
  have hs (g : Fin 5 → R) : (I.map g).sum = ∑ i, g i := by
    unfold I
    rw [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]
  change (α*top)*(I.map f).sum = β*(I.map fun i => ε i*(U i*U i*q i*v i)).sum
  rw [hs, hs, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => term i)

#print axioms clear_sum
end RKResearch.Certified.SDIRK8ACWordWitness.ForkGate
