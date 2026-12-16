module

public import RKCert.ReviewedNative.NewtonTailFeed
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Reflected power-basis adjoints of the solved reverse ladder -/

namespace RKResearch.Certified.NewtonTail

open Polynomial TwoOrderMomentTail OrderDual
open scoped Matrix Polynomial

variable {η K : Type*} [Field K] {a : ℕ}

private def reverseIndices (a j : ℕ) : Finset (Fin a) :=
  Finset.univ.filter fun i => i.val < j

private theorem map_reverseIndices (j : ℕ) (fits : j ≤ a) :
    (reverseIndices a j).map Fin.valEmbedding = Finset.range j := by
  ext k
  simp only [Finset.mem_map, Finset.mem_range, reverseIndices, Finset.mem_filter,
    Finset.mem_univ, true_and, Fin.valEmbedding_apply]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact hi
  · intro hk
    exact ⟨⟨k,hk.trans_le fits⟩, hk, rfl⟩

private theorem card_reverseIndices (j : ℕ) (fits : j ≤ a) :
    (reverseIndices a j).card = j := by
  rw [← Finset.card_map Fin.valEmbedding, map_reverseIndices j fits, Finset.card_range]

private theorem reverseNodal_degree (x : Fin a → K) (j : ℕ) (fits : j ≤ a) :
    (reverseNodal x j).natDegree = j := by
  exact Lagrange.natDegree_nodal.trans (card_reverseIndices j fits)

private theorem reverseNodal_top (x : Fin a → K) (j : ℕ) (fits : j ≤ a) :
    (reverseNodal x j).coeff j = 1 := by
  have monic : (reverseNodal x j).Monic := Lagrange.nodal_monic
  have lead : (reverseNodal x j).coeff (reverseNodal x j).natDegree = 1 :=
    coeff_natDegree.trans monic
  simpa only [reverseNodal_degree x j fits] using lead

/-- The final physical knot has reverse index zero. -/
def reflectedSite (γ : K) (i : Fin a) : K :=
  1 - (2*(i.val : K)+1)*γ

private theorem reflected_sum (γ : K) (j : ℕ) (fits : j ≤ a) :
    (∑ i ∈ reverseIndices a j, reflectedSite (a:=a) γ i) =
      (j : K)*(1-(j : K)*γ) := by
  let f := fun i : ℕ => (1 : K) - (2*(i : K)+1)*γ
  change (∑ i ∈ reverseIndices a j, f (Fin.valEmbedding i)) = _
  rw [← Finset.sum_map (reverseIndices a j) Fin.valEmbedding f, map_reverseIndices j fits]
  clear fits
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [f, Nat.cast_succ]
    ring

private theorem reverseNodal_second (γ : K) (j : ℕ) (fits : j ≤ a) (pos : 0 < j) :
    (reverseNodal (reflectedSite (a:=a) γ) j).coeff (j-1) =
      -((j : K)*(1-(j : K)*γ)) := by
  let s := reverseIndices a j
  have card : s.card = j := card_reverseIndices j fits
  have hs : 0 < s.card := by omega
  change (∏ i ∈ s, (X - C (reflectedSite γ i))).coeff (j-1) = _
  rw [← card, prod_X_sub_C_coeff_card_pred _ _ hs, card, reflected_sum γ j fits]

private noncomputable def reverseFrame (x : Fin a → K) : Matrix (Fin a) (Fin a) K :=
  fun j k => (reverseNodal x j.val).coeff k.val

private theorem reverseFrame_lower (x : Fin a → K) : (reverseFrame x).IsLowerTriangular := by
  intro i j h
  change i.val < j.val at h
  exact coeff_eq_zero_of_natDegree_lt
    (by rw [reverseNodal_degree x i.val i.isLt.le]; exact h)

private theorem reverseFrame_det (x : Fin a → K) : (reverseFrame x).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (reverseFrame_lower x)]
  simp only [reverseFrame, reverseNodal_top x _ (Fin.isLt _).le, Finset.prod_const_one]

private theorem reverseFrame_unit (x : Fin a → K) : IsUnit (reverseFrame x).det := by
  rw [reverseFrame_det]
  exact isUnit_one

private theorem reverseFrame_inv_lower (x : Fin a → K) :
    ((reverseFrame x)⁻¹).IsLowerTriangular := by
  let : Invertible (reverseFrame x) := Matrix.invertibleOfIsUnitDet _ (reverseFrame_unit x)
  exact Matrix.blockTriangular_inv_of_blockTriangular (reverseFrame_lower x)

/-- The Newton-basis image of a monic Newton row before change to
the power-row basis. -/
private noncomputable def newtonAdjoint (γ : K) (x : Fin a → K) :
    Matrix (Fin a) (Fin (a+1)) K :=
  fun j k => γ * (reverseNodal x j.val).coeff k.val -
    (reverseNodal x (j.val+1)).coeff k.val / ((j.val+1 : ℕ) : K)

private theorem newtonAdjoint_bound (γ : K) (x : Fin a → K) {j : Fin a} {k : Fin (a+1)}
    (deep : j.val+1 < k.val) : newtonAdjoint γ x j k = 0 := by
  have h0 := coeff_eq_zero_of_natDegree_lt
    (p:=reverseNodal x j.val) (n:=k.val) (by rw [reverseNodal_degree x _ j.isLt.le]; omega)
  have h1 := coeff_eq_zero_of_natDegree_lt
    (p:=reverseNodal x (j.val+1)) (n:=k.val) (by rw [reverseNodal_degree x _ j.isLt]; omega)
  rw [newtonAdjoint, h0, h1, mul_zero, zero_div, sub_zero]

private theorem mul_reflected_succ {ρ : Type*}
    (M : Matrix ρ (Fin a) K) (j : ρ) (k : Fin a) :
    (M * reflectedTarget (K:=K) a) j k.succ = - M j k / ((k.val+1 : ℕ) : K) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single k]
  · simp [reflectedTarget, div_eq_mul_inv]
  · intro i _ ne
    have ns : k.succ ≠ i.succ := fun e => ne (Fin.succ_inj.mp e).symm
    simp [reflectedTarget, ns]
  · simp

/-- On the actual reflected ladder, both leading degrees cancel
before changing basis. This includes the constant row j=0. -/
private theorem reflected_newton_front (γ : K)
    (paid : ∀ k, 0<k → k≤a → (k : K) ≠ 0) (j : Fin a) (k : Fin (a+1)) (touch : j.val ≤ k.val) :
    (show Matrix (Fin a) (Fin (a+1)) K from
      reverseFrame (reflectedSite (a:=a) γ) * reflectedTarget (K:=K) a -
        newtonAdjoint γ (reflectedSite γ)) j k = 0 := by
  let x : Fin a → K := reflectedSite γ
  change (reverseFrame x * reflectedTarget (K:=K) a) j k - newtonAdjoint γ x j k = 0
  rw [sub_eq_zero]
  revert touch
  refine Fin.cases ?_ (fun l h => ?_) k
  · intro h
    have j0 : j.val = 0 := Nat.eq_zero_of_le_zero h
    have j1 : j.val+1 ≤ a := j.isLt
    have top : (reverseNodal x j.val).coeff 0 = 1 := by
      simpa only [j0] using reverseNodal_top x _ j.isLt.le
    have second : (reverseNodal x (j.val+1)).coeff 0 = -(1-γ) := by
      have hs := reverseNodal_second (a:=a) γ (j.val+1) j1 (by omega)
      simpa only [x, j0, Nat.zero_add, Nat.reduceSub, Nat.cast_one, one_mul] using hs
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · have no : (0 : Fin (a+1)) ≠ j.succ := Ne.symm (Fin.succ_ne_zero j)
      have t1 : reflectedTarget (K:=K) a j 0 = 1 := by
        simp [reflectedTarget, no, j0]
      rw [t1, mul_one, reverseFrame, reverseNodal_top x _ j.isLt.le,
        newtonAdjoint, Fin.val_zero, top, second, j0]
      simp
    · intro i _ ne
      have lt : j.val < i.val := by
        rw [j0]
        exact Nat.pos_of_ne_zero fun z => ne (Fin.ext (z.trans j0.symm))
      rw [reverseFrame_lower x (show toDual i < toDual j from lt), zero_mul]
    · simp
  · have ls : l.val+1 ≤ a := l.isLt
    rw [mul_reflected_succ]
    change j.val ≤ l.val+1 at h
    simp only [newtonAdjoint, reverseFrame, Fin.val_succ]
    rcases lt_trichotomy l.val j.val with before | same | after
    · have eq : l.val+1 = j.val := by omega
      have leq : l.val = j.val-1 := by omega
      have htop := reverseNodal_top x j.val j.isLt.le
      have hc0 := reverseNodal_second (a:=a) γ j.val j.isLt.le (by omega)
      have hc1 : (reverseNodal (reflectedSite (a:=a) γ) (j.val+1)).coeff j.val =
          -(((j.val+1 : ℕ) : K)*(1-((j.val+1 : ℕ) : K)*γ)) := by
        simpa only [Nat.add_sub_cancel] using reverseNodal_second (a:=a) γ (j.val+1) j.isLt (by omega)
      rw [eq, leq, htop, show x=reflectedSite γ from rfl, hc0, hc1]
      have h0 : (j.val : K) ≠ 0 := paid _ (by omega) j.isLt.le
      have h1 : ((j.val+1 : ℕ) : K) ≠ 0 := paid _ (by omega) j.isLt
      field_simp [h0,h1]
      simp only [Nat.cast_add, Nat.cast_one]
      ring
    · have lk : l=j := Fin.ext same
      subst l
      have zero : (reverseNodal x j.val).coeff (j.val+1) = 0 :=
        coeff_eq_zero_of_natDegree_lt (by rw [reverseNodal_degree x _ j.isLt.le]; omega)
      rw [reverseNodal_top x _ j.isLt.le, reverseNodal_top x _ j.isLt, zero,
        mul_zero, zero_sub, neg_div]
    · have z0 : (reverseNodal x j.val).coeff l.val = 0 :=
        coeff_eq_zero_of_natDegree_lt (by rw [reverseNodal_degree x _ j.isLt.le]; exact after)
      have z1 : (reverseNodal x j.val).coeff (l.val+1) = 0 :=
        coeff_eq_zero_of_natDegree_lt (by rw [reverseNodal_degree x _ j.isLt.le]; omega)
      have z2 : (reverseNodal x (j.val+1)).coeff (l.val+1) = 0 :=
        coeff_eq_zero_of_natDegree_lt (by rw [reverseNodal_degree x _ j.isLt]; omega)
      simp only [z0,z1,z2, mul_zero, neg_zero, zero_div, sub_zero]

private theorem momentRows_coeff_action {ρ : Type*} (n : ℕ)
    (P : ρ → K[X]) (bound : ∀ j, (P j).natDegree < n) (w c : η → K) :
    (show Matrix ρ (Fin n) K from fun j k => (P j).coeff k.val) * momentRows n w c =
      (fun j i => w i * (P j).eval (c i)) := by
  ext j i
  have value : (P j).eval (c i) =
      ∑ k : Fin n, (P j).coeff k.val * c i ^ k.val := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (P j).coeff k * c i ^ k)]
    have h := congrArg (fun f : K[X] => f.eval (c i)) ((P j).as_sum_range_C_mul_X_pow' (bound j))
    simpa only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X] using h
  rw [value]
  change (∑ k : Fin n, (P j).coeff k.val * (w i * c i ^ k.val)) = _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem reverseFrame_reads (w c : η ⊕ Fin a → K) :
    reverseFrame (c ∘ Sum.inr) * momentRows a w c = reverseRows w c :=
  momentRows_coeff_action a (fun j : Fin a => reverseNodal (c ∘ Sum.inr) j.val)
    (fun j => by rw [reverseNodal_degree _ _ j.isLt.le]; exact j.isLt) w c

private theorem newtonAdjoint_reads (γ : K) (w c : η ⊕ Fin a → K) :
    newtonAdjoint γ (c ∘ Sum.inr) * momentRows (a+1) w c =
      γ • reverseRows w c + reverseStrictTarget w c := by
  let x : Fin a → K := c ∘ Sum.inr
  let P := fun j : Fin a => C γ * reverseNodal x j.val -
    C (1/((j.val+1 : ℕ) : K)) * reverseNodal x (j.val+1)
  have bound (j : Fin a) : (P j).natDegree < a+1 := by
    apply lt_of_le_of_lt (natDegree_sub_le _ _)
    apply max_lt
    · exact (natDegree_C_mul_le _ _).trans_lt
        (by rw [reverseNodal_degree _ _ j.isLt.le]; omega)
    · exact (natDegree_C_mul_le _ _).trans_lt
        (by rw [reverseNodal_degree _ _ j.isLt]; omega)
  have ctx : (fun j (k : Fin (a+1)) => (P j).coeff k.val) = newtonAdjoint γ x := by
    funext j k
    simp only [P, coeff_sub, coeff_C_mul, newtonAdjoint, div_eq_mul_inv]
    ring
  rw [← ctx, momentRows_coeff_action _ _ bound w c]
  ext j i
  simp only [P, eval_sub, eval_mul, eval_C, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, reverseRows, reverseStrictTarget, x, div_eq_mul_inv]
  ring

/-- Convert the exact realized reverse Newton rows into the two
power-basis banks expected by the ordinary rooted-order theorem.
The second bank has the strict lower-degree cap because the
reflected physical ladder cancels both leading degrees. -/
theorem exists_reflected_power_adjoints_of_paid_casts [Fintype η] [DecidableEq η]
    (γ : K) (paid : ∀ k, 0<k → k≤a → (k : K) ≠ 0) (w c : η ⊕ Fin a → K)
    (knots : c ∘ Sum.inr = reflectedSite γ)
    (S : Matrix (η ⊕ Fin a) (η ⊕ Fin a) K)
    (solve : reverseRows w c * S = reverseStrictTarget w c) :
    ∃ G H : Matrix (Fin a) (Fin (a+1)) K,
      momentRows a w c * (γ • 1 + S) = G * momentRows (a+1) w c ∧
      (∀ j k, j.val+1 < k.val → G j k = 0) ∧
      (∀ j k, j.val ≤ k.val → H j k = 0) ∧ G+H = reflectedTarget a := by
  let x : Fin a → K := c ∘ Sum.inr
  let N := reverseFrame x
  let Q := newtonAdjoint γ x
  let R := reflectedTarget (K:=K) a
  let G := N⁻¹ * Q
  let H := R-G
  have unit : IsUnit N.det := reverseFrame_unit x
  have inv : N⁻¹ * N = 1 := Matrix.nonsing_inv_mul _ unit
  have lower := reverseFrame_inv_lower x
  have cert : N * (momentRows a w c * (γ • 1 + S)) = Q * momentRows (a+1) w c := by
    rw [← Matrix.mul_assoc, show N * momentRows a w c = reverseRows w c from reverseFrame_reads w c,
      show Q * momentRows (a+1) w c = _ from newtonAdjoint_reads γ w c,
      Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, solve]
  refine ⟨G,H,?_,?_,?_,?_⟩
  · rw [show G * momentRows (a+1) w c = N⁻¹ * (Q * momentRows (a+1) w c)
        by rw [← Matrix.mul_assoc], ← cert, ← Matrix.mul_assoc, inv, Matrix.one_mul]
  · intro j k high
    rw [show G = N⁻¹ * Q from rfl, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro l _
    by_cases step : j.val < l.val
    · exact mul_eq_zero.mpr (Or.inl (lower (show toDual l < toDual j from step)))
    · have hz : Q l k = 0 := newtonAdjoint_bound γ x (by omega : l.val+1 < k.val)
      exact mul_eq_zero.mpr (Or.inr hz)
  · intro j k high
    have eq : H = N⁻¹ * (N*R-Q) := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, inv, Matrix.one_mul]
    rw [eq, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro l _
    by_cases step : j.val < l.val
    · exact mul_eq_zero.mpr (Or.inl (lower (show toDual l < toDual j from step)))
    · have z : ((N*R-Q) : Matrix (Fin a) (Fin (a+1)) K) l k = 0 := by
        dsimp only [N, R, Q, x]
        rw [knots]
        exact reflected_newton_front γ paid l k (by omega)
      exact mul_eq_zero.mpr (Or.inr z)
  · change G+(R-G)=R
    abel

theorem exists_reflected_power_adjoints [CharZero K] [Fintype η] [DecidableEq η]
    (γ : K) (w c : η ⊕ Fin a → K)
    (knots : c ∘ Sum.inr = reflectedSite γ)
    (S : Matrix (η ⊕ Fin a) (η ⊕ Fin a) K)
    (solve : reverseRows w c * S = reverseStrictTarget w c) :
    ∃ G H : Matrix (Fin a) (Fin (a+1)) K,
      momentRows a w c * (γ • 1 + S) = G * momentRows (a+1) w c ∧
      (∀ j k, j.val+1 < k.val → G j k = 0) ∧
      (∀ j k, j.val ≤ k.val → H j k = 0) ∧ G+H = reflectedTarget a :=
  exists_reflected_power_adjoints_of_paid_casts γ (fun _ positive _ => Nat.cast_ne_zero.mpr positive.ne')
    w c knots S solve

end RKResearch.Certified.NewtonTail
