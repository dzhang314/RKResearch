module

public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! Collapse even reflected moments to the squared head nodes. The
factorization uses only reflection, not RK order or polynomial degrees. -/
namespace RKResearch.Certified.ReflectedNodal
open scoped BigOperators

def head {n : ℕ} (i : Fin n) : Fin (n+n) := Fin.castAdd n i

private theorem head_injective {n : ℕ} : Function.Injective (head (n := n)) :=
  fun _ _ h => Fin.ext (congrArg (fun j : Fin (n+n) => j.val) h)

private theorem head_ne_reflected {n : ℕ} (i j : Fin n) : head i ≠ (head j).rev := by
  intro h
  have hv := congrArg Fin.val h
  simp only [head, Fin.rev_castAdd, ← Fin.natAdd_eq_addNat, Fin.val_natAdd, Fin.val_castAdd] at hv
  have hi := i.isLt
  omega

@[to_additive]
theorem prod_univ_reflected {n : ℕ} {M : Type*} [CommMonoid M] (f : Fin (n+n) → M) :
    (∏ i, f i) = (∏ i, f (head i)) * ∏ i, f (head i).rev := by
  rw [Fin.prod_univ_add (a := n) (b := n)]
  congr 1
  refine Fintype.prod_equiv (Fin.revPerm : Fin n ≃ Fin n) _ _ (fun i => ?_)
  simp only [head, Fin.rev_castAdd, Fin.revPerm_apply, Fin.rev_rev, Fin.natAdd_eq_addNat]

private theorem prod_erase_ite {α M : Type*} [Fintype α] [DecidableEq α] [CommMonoid M]
    (i : α) (f : α → M) :
    (∏ j ∈ Finset.univ.erase i, f j) = ∏ j, if j = i then 1 else f j := by
  rw [← Finset.filter_ne', Finset.prod_filter]
  exact Finset.prod_congr rfl fun j _ => by by_cases h : j = i <;> simp [h]

def centered {K : Type*} [Ring K] {n : ℕ} (x : Fin (n+n) → K) (z : K) (i : Fin n) : K :=
  2*x (head i)-z

private theorem centered_eq_diff {K : Type*} [CommRing K] {n : ℕ}
    (x : Fin (n+n) → K) (z : K) (hx : ∀ i, x i.rev = z-x i) (i : Fin n) :
    centered x z i = x (head i)-x (head i).rev := by
  rw [centered, hx]
  ring

theorem centered_ne_zero {K : Type*} [CommRing K] {n : ℕ}
    (x : Fin (n+n) → K) (z : K) (inj : Function.Injective x)
    (hx : ∀ i, x i.rev = z-x i) (i : Fin n) : centered x z i ≠ 0 := by
  rw [centered_eq_diff x z hx]
  exact sub_ne_zero.mpr fun h => head_ne_reflected i i (inj h)

def square {K : Type*} [Ring K] {n : ℕ} (x : Fin (n+n) → K) (z : K) (i : Fin n) : K :=
  centered x z i ^ 2

def value {K : Type*} [Field K] {n : ℕ} (x p : Fin (n+n) → K) (z : K) (l : Fin n → K)
    (i : Fin n) : K :=
  p (head i) * p (head i).rev / (centered x z i * l i)

section Algebra
variable {K : Type*} [Field K] [NeZero (2 : K)] {n : ℕ}

private theorem four_ne_zero : (4 : K) ≠ 0 := by
  rw [show (4 : K) = 2*2 by ring]
  exact mul_ne_zero (NeZero.ne _) (NeZero.ne _)

omit [NeZero (2 : K)] in
private theorem square_sub (a b z : K) :
    (2*a-z)^2-(2*b-z)^2 = 4*((a-b)*(a-(z-b))) := by ring

theorem square_injective (x : Fin (n+n) → K) (z : K) (inj : Function.Injective x)
    (hx : ∀ i, x i.rev = z-x i) : Function.Injective (square x z) := by
  intro i j h
  have he := sub_eq_zero.mpr h
  simp only [square, centered, square_sub, ← hx] at he
  rcases mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left four_ne_zero) with hm | hm
  · exact head_injective (inj (sub_eq_zero.mp hm))
  · exact (head_ne_reflected i j (inj (sub_eq_zero.mp hm))).elim

omit [NeZero (2 : K)] in
private theorem nodalDen_head (x : Fin (n+n) → K) (z : K)
    (hx : ∀ i, x i.rev = z-x i) (i : Fin n) :
    (4 : K)^(n-1) * (∏ j ∈ Finset.univ.erase (head i), (x (head i)-x j)) =
      centered x z i * ∏ j ∈ Finset.univ.erase i, (square x z i-square x z j) := by
  let a (j : Fin n) := x (head i)-x (head j)
  let r (j : Fin n) := x (head i)-x (head j).rev
  let s := (Finset.univ : Finset (Fin n)).erase i
  have hp : (∏ j ∈ Finset.univ.erase (head i), (x (head i)-x j)) =
      (∏ j ∈ s, a j)*(∏ j, r j) := by
    rw [prod_erase_ite, prod_univ_reflected]
    congr 1
    · rw [show s = Finset.univ.erase i by rfl, prod_erase_ite]
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : j = i
      · subst j
        simp only [ite_true]
      · rw [ite_eq_right (fun h => hj (head_injective h)), ite_eq_right hj]
    · exact Finset.prod_congr rfl (fun j _ => ite_eq_right (head_ne_reflected i j).symm)
  have hr : r i = centered x z i := (centered_eq_diff x z hx i).symm
  have hn : s.card = n-1 := by simp only [s, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]
  rw [hp, ← Finset.mul_prod_erase _ r (Finset.mem_univ i)]
  calc
    _ = r i * ∏ j ∈ s, (4*(a j*r j)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, hn]
      ac_rfl
    _ = _ := by
      rw [hr]
      refine congrArg (centered x z i * ·) (Finset.prod_congr rfl fun j _ => ?_)
      simp only [square, centered, square_sub, a, r, hx]

/-- The mirror of the head node contributes the single unsquared factor;
all other differences group in pairs. -/
theorem nodalWeight_head (x : Fin (n+n) → K) (z : K)
    (hx : ∀ i, x i.rev = z-x i) (i : Fin n) :
    Lagrange.nodalWeight Finset.univ x (head i) =
      (4 : K)^(n-1)*Lagrange.nodalWeight Finset.univ (square x z) i / centered x z i := by
  simp only [Lagrange.nodalWeight_eq_eval_nodal_erase_inv, Lagrange.eval_nodal]
  have hh := congrArg Inv.inv (nodalDen_head x z hx i)
  simp only [mul_inv_rev] at hh
  calc
    _ = ((∏ j ∈ Finset.univ.erase (head i), (x (head i)-x j))⁻¹ * ((4 : K)^(n-1))⁻¹) *
        (4 : K)^(n-1) := by rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ four_ne_zero), mul_one]
    _ = _ := by rw [hh, div_eq_mul_inv]; ring

/-- Every even reflected double-defect moment equals a single sum at
the squared head nodes. No injectivity or nonzero stage factor is
needed once the head nodal read and reflected defect quotient are given. -/
theorem even_self_pair_eq_nodal (x b g p : Fin (n+n) → K) (z : K) (l : Fin n → K)
    (hx : ∀ i, x i.rev = z-x i) (hb : ∀ i, b i.rev = b i)
    (hp : ∀ i, b (head i) * g (head i) = p (head i) *
      Lagrange.nodalWeight Finset.univ x (head i))
    (ht : ∀ i, g (head i).rev = -p (head i).rev / l i) (e : ℕ) :
    (∑ i, b i * (2*x i-z)^(2*e) * (g i.rev*g i)) =
      ∑ i, (-2*(4 : K)^(n-1)) * Lagrange.nodalWeight Finset.univ (square x z) i *
        ((square x z i)^e * value x p z l i) := by
  let f (i : Fin (n+n)) := b i * (2*x i-z)^(2*e) * (g i.rev*g i)
  have hf (i : Fin (n+n)) : f i.rev = f i := by
    have hs : (2*(z-x i)-z)^2 = (2*x i-z)^2 := by ring
    simp only [f, hb, hx, pow_mul, hs, Fin.rev_rev, mul_comm (g i) (g i.rev)]
  calc
    _ = ∑ i : Fin n, 2*f (head i) := by
      change (∑ i, f i) = _
      rw [sum_univ_reflected]
      simp only [hf, two_mul, Finset.sum_add_distrib]
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      calc
        _ = 2*((b (head i)*g (head i))*(2*x (head i)-z)^(2*e)*g (head i).rev) := by
          dsimp only [f]
          ring
        _ = _ := by
          rw [hp i, ht i, nodalWeight_head x z hx i, pow_mul]
          simp only [value, square, centered, div_eq_mul_inv, mul_inv_rev]
          ring

end Algebra
end RKResearch.Certified.ReflectedNodal
