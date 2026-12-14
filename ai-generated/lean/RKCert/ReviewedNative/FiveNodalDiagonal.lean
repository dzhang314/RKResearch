module

public import Mathlib.LinearAlgebra.Lagrange
import RKCert.ReviewedNative.SignedCofactorMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section

namespace RKCert.ReviewedNative.FiveNodalDiagonal

open Polynomial RKResearch.Certified.SignedCofactorMoments
open scoped BigOperators

noncomputable section
variable {K : Type*} [Field K]

abbrev nodal (y : Fin 5→K) : K[X] := Lagrange.nodal Finset.univ y

def slope (y : Fin 5→K) (j : Fin 5) : K := (nodal y).derivative.eval (y j)

theorem slope_eq_prod (y : Fin 5→K) (j : Fin 5) :
    slope y j = ∏ k ∈ (Finset.univ : Finset (Fin 5)).erase j, (y j-y k) := by
  rw [slope,Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ j),
    Lagrange.eval_nodal]

theorem slope_ne_zero {y : Fin 5→K} (inj : Function.Injective y) (j : Fin 5) :
    slope y j≠0 := by
  rw [slope_eq_prod]
  exact Finset.prod_ne_zero_iff.mpr fun k hk =>
    sub_ne_zero.mpr (fun e => (Finset.mem_erase.mp hk).1 (inj e.symm))

/-- Three vanishing moments make the derivative-scaled row affine. -/
theorem row_affine {y : Fin 5→K} :
    (inj : Function.Injective y) → ∀ {v : Fin 5→K},
      (mom : ∀ k : ℕ, k≤2 → ∑ j, v j*(y j)^k=0) →
      ∃ a b : K, ∀ j, v j*slope y j=a+b*y j := by
  intro _ v mom
  let G := cofactorNumerator Finset.univ y v
  have hc : (Finset.univ : Finset (Fin 5)).card = 5 := by decide
  have g2 : G.degree < ((2 : ℕ) : WithBot ℕ) := by
    simpa only [G, hc] using
      (cofactorNumerator_degree_lt_iff Finset.univ y v 3).mpr
        (fun k hk => mom k (Nat.le_of_lt_succ hk))
  have g1 : G.natDegree ≤ 1 := natDegree_le_iff_coeff_eq_zero.mpr
    (fun n hn => (degree_lt_iff_coeff_zero G 2).mp g2 n (Nat.succ_le_of_lt hn))
  obtain ⟨b, a, hG⟩ := exists_eq_X_add_C_of_natDegree_le_one g1
  refine ⟨a, b, fun j => ?_⟩
  have hj := cofactorNumerator_eval y v (Finset.mem_univ j)
  rw [RKResearch.Certified.PaidBarycentric.Den, ← slope_eq_prod y j] at hj
  change G.eval (y j) = v j * slope y j at hj
  rw [← hj, hG]
  simp only [eval_add, eval_mul, eval_C, eval_X, add_comm]

/-- For a symmetric five-row matrix that kills all polynomial data
of degree at most two, its derivative-scaled diagonal is quadratic. -/
theorem exists_diagonal_quadratic {y : Fin 5→K} (inj : Function.Injective y)
    (T : Fin 5→Fin 5→K) (symm : ∀ i j, T i j=T j i) (a : Fin 5→K)
    (diag : ∀ i, T i i=-(a i)^2)
    (ker : ∀ i (k : ℕ), k≤2 → ∑ j, T i j*(y j)^k=0) :
    ∃ H : K[X], H.natDegree≤2 ∧
      ∀ i, H.eval (y i)=(a i*slope y i)^2 := by
  let S (i j : Fin 5) := slope y i*T i j*slope y j
  let δ := y 1-y 0
  have dn : δ≠0 := sub_ne_zero.mpr (fun e => (by decide : (1:Fin 5)≠0) (inj e))
  have sm (i j : Fin 5) : S i j=S j i := by
    dsimp [S]
    rw [symm i j]
    ring
  have rows (i j : Fin 5) :
      S i j=S i 0+(S i 1-S i 0)*((y j-y 0)/δ) := by
    obtain ⟨u,v,h⟩ := row_affine inj (ker i)
    have form (j : Fin 5) : S i j=slope y i*(u+v*y j) := by
      dsimp only [S]
      rw [mul_assoc,h j]
    rw [form j,form 0,form 1]
    field_simp [dn]
    dsimp only [δ]
    ring
  have cols (i j : Fin 5) :
      S i j=S 0 j+(S 1 j-S 0 j)*((y i-y 0)/δ) := by
    calc
      S i j=S j i := sm i j
      _ = S j 0+(S j 1-S j 0)*((y i-y 0)/δ) := rows j i
      _ = _ := by rw [sm j 0,sm j 1]
  let L : K[X] := C δ⁻¹*(X-C (y 0))
  let R (j : Fin 5) : K[X] := C (S 0 j)+C (S 1 j-S 0 j)*L
  have lD : L.natDegree≤1 :=
    (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C (y 0)).le
  have rD (j : Fin 5) : (R j).natDegree≤1 := natDegree_add_le_of_degree_le (by simp)
    ((natDegree_C_mul_le _ _).trans lD)
  have lv (i : Fin 5) : L.eval (y i)=(y i-y 0)/δ := by
    simp only [L,eval_mul,eval_sub,eval_X,eval_C,div_eq_mul_inv]
    ring
  have rv (i j : Fin 5) : (R j).eval (y i)=S i j := by
    rw [cols i j]
    simp only [R,eval_add,eval_mul,eval_C,lv]
  refine ⟨-(R 0+(R 1-R 0)*L),?_,?_⟩
  · exact natDegree_neg_le_of_le (natDegree_add_le_of_degree_le ((rD 0).trans (by decide))
      (natDegree_mul_le_of_le (natDegree_sub_le_of_le (rD 1) (rD 0)) lD))
  · intro i
    simp only [eval_neg,eval_add,eval_sub,eval_mul,rv,lv]
    rw [←rows i i]
    dsimp only [S]
    rw [diag i]
    ring

end
end RKCert.ReviewedNative.FiveNodalDiagonal
