module

public import RKCert.ReviewedNative.Chronological.Band
public import RKCert.ReviewedNative.ACWordSeparation

import Mathlib.Tactic.LinearCombination
import Lean.Elab.Tactic.Omega

public section

namespace RKResearch.Certified.Graded.Chronological

open Module RKResearch
open scoped BigOperators

variable {K : Type*} [Field K]

/-- On the given six-input scan, one native exit direction pays
both operators, including the seventh output. The centered primitive
identity and the zero-clock guard are two direct consequences. -/
theorem forward_word_six_common_exit {s p : ℕ}
    {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1) → K}
    (ho : HasACWordOrder p A b) (hp : 7 ≤ p)
    (cap : finrank K (acWordZeroSpace A 7) ≤ finrank K (acWordZeroSpace A 6) + 1) :
    let U := acWordZeroSpace A 6
    let f (j : Fin 7) := normalize U (nodes A ^ (j.val+1))
    ∀ C : WeakRowCompression (d:=5) (fun j => f j.castSucc) ((normalize U).comp (mat A)),
      let P (j : Fin 7) (i : Fin 6) := f j (C.label i)
      let x (i : Fin 6) := nodes A (C.label i)
      let n (j : Fin 6) : K := ((j.val+2 : ℕ) : K)
      ∃ u w a : Fin 6 → K, u 0 = 1 ∧
        (∀ i j, P j.succ i = x i * P j.castSucc i + u i*w j) ∧
        (∀ i j, P j.succ i = n j*((∑ l, C.B i l * P j.castSucc l) + u i*a j)) ∧
        (∀ i j, n j*((∑ l, C.B i l * P j.castSucc l) - u i*C.B 0 0*P j.castSucc 0) =
          x i*P j.castSucc i-x 0*u i*P j.castSucc 0) ∧
        (∀ i ≠ 0, x i = 0 → x 0*u i ≠ 0) := by
  let U := acWordZeroSpace A 6
  let V := acWordZeroSpace A 7
  let N := normalize U
  let c := nodes A
  let T := mat A
  let Z := LinearMap.mulLeft K c
  let h (j : Fin 7) := c ^ (j.val+1)
  let f (j : Fin 7) := N (h j)
  dsimp only
  intro C
  let P (j : Fin 7) (i : Fin 6) := f j (C.label i)
  let x (i : Fin 6) := c (C.label i)
  let n (j : Fin 6) : K := ((j.val+2 : ℕ) : K)
  let R : Stages K (s+1) →ₗ[K] Stages K 6 :=
    LinearMap.pi fun i => LinearMap.proj (C.label i)
  let W₀ := V.map N
  let W := W₀.map R
  have inc : U ≤ V := acWordZeroSpace_mono A (by decide)
  have clT : U ≤ V.comap T := mat_acWordZeroSpace ho 6 hp
  have clZ : U ≤ V.comap Z := diag_acWordZeroSpace A 6
  have small : finrank K W ≤ 1 := by
    have lc : finrank K W ≤ finrank K W₀ := Submodule.finrank_map_le _ _
    have eq : finrank K W₀ + finrank K U = finrank K V := finrank_map_normalize_add inc
    change finrank K V ≤ finrank K U + 1 at cap
    omega
  obtain ⟨u,line⟩ := line_of_finrank_le_one small
  have paid (j : Fin 6) :
      (n j) • T (h j.castSucc) - h j.succ ∈ V :=
    acWordZeroSpace_mono A (by have := j.isLt; omega)
      (monomialStageDefect_mem_acWordZeroSpace A (j.val+1))
  have clockW (j : Fin 6) :
      R (f j.succ - Z (f j.castSucc)) ∈ W := by
    have raw : h j.succ - Z (h j.castSucc) ∈ V := by
      rw [show Z (h j.castSucc) = h j.succ from (pow_succ' _ _).symm, sub_self]
      exact V.zero_mem
    have z := normalize_transport clZ raw
    rw [normalize_on_diag] at z
    exact Submodule.mem_map_of_mem z
  have primitiveW (j : Fin 6) :
      R (f j.succ - (n j) • N (T (f j.castSucc))) ∈ W := by
    have pg : U ≤ V.comap ((n j) • T) := fun v hv => V.smul_mem _ (clT hv)
    have raw := V.neg_mem (paid j)
    rw [neg_sub] at raw
    have z := normalize_transport pg (v := h j.castSucc) (w := h j.succ) raw
    simp only [LinearMap.smul_apply, map_smul] at z
    exact Submodule.mem_map_of_mem z
  choose w hw using fun j => line _ (clockW j)
  choose a₀ ha₀ using fun j => line _ (primitiveW j)
  let a (j : Fin 6) := a₀ j / n j
  have nzN (j : Fin 6) : n j ≠ 0 :=
    (ho.hasQuadratureOrder.isUnit (n := j.val+2) (by omega) (by have := j.isLt; omega)).ne_zero
  have clk (i j : Fin 6) : P j.succ i = x i*P j.castSucc i+u i*w j := by
    have eq := congrFun (hw j) i
    change P j.succ i - x i*P j.castSucc i = w j*u i at eq
    exact eq_add_of_sub_eq (by simpa only [mul_comm (w j)] using eq) |>.trans (add_comm _ _)
  have prim (i j : Fin 6) :
      P j.succ i = n j*((∑ l, C.B i l*P j.castSucc l)+u i*a j) := by
    have eq := congrFun (ha₀ j) i
    change P j.succ i-n j*N (T (f j.castSucc)) (C.label i)=a₀ j*u i at eq
    have taps : N (T (f j.castSucc)) (C.label i) = ∑ l, C.B i l*P j.castSucc l := C.causal i j
    rw [taps] at eq
    have rescale : n j*(u i*a j) = a₀ j*u i := by
      dsimp only [a]
      rw [mul_left_comm (n j), mul_div_cancel₀ _ (nzN j), mul_comm]
    rw [mul_add,rescale]
    exact eq_add_of_sub_eq eq |>.trans (add_comm _ _)
  have anchorW : R (f 0-Z (N 1)) ∈ W := by
    have raw : h 0-Z 1 ∈ V := by
      change c ^ (0+1) - c * 1 ∈ V
      rw [zero_add, pow_one, mul_one, sub_self]
      exact V.zero_mem
    have eq := normalize_transport clZ raw
    rw [normalize_on_diag] at eq
    exact Submodule.mem_map_of_mem eq
  obtain ⟨β,hβ⟩ := line _ anchorW
  have anchor (i : Fin 6) : P 0 i = x i*(N 1) (C.label i)+u i*β := by
    have e := congrFun hβ i
    change P 0 i-x i*(N 1) (C.label i)=β*u i at e
    exact eq_add_of_sub_eq e |>.trans (by rw [add_comm, mul_comm β])
  have firstNZ (i : Fin 6) (ui : u i = 0) : P 0 i ≠ 0 := by
    intro zero
    apply C.independent.ne_zero i
    funext j
    change P j.castSucc i = 0
    induction j using Fin.induction with
    | zero => exact zero
    | succ j ih =>
      rw [Fin.castSucc_succ, clk, ih, ui, mul_zero, zero_mul, add_zero]
  have headDiag (j : Fin 6) :
      (∑ l, C.B 0 l*P j.castSucc l) = C.B 0 0*P j.castSucc 0 := by
    rw [Finset.sum_eq_single (0 : Fin 6)]
    · intro l _ ln
      rw [C.weak 0 l (Fin.pos_iff_ne_zero.mpr ln), zero_mul]
    · simp
  have headNZ : u 0 ≠ 0 := by
    intro hz
    have tNZ : x 0 ≠ 0 := fun tx => firstNZ 0 hz (by simpa only [tx,hz,zero_mul,add_zero] using anchor 0)
    have headClock (j : Fin 6) : P j.succ 0 = x 0*P j.castSucc 0 := by
      simpa only [hz,zero_mul,add_zero] using clk 0 j
    have headPrimitive (j : Fin 6) : P j.succ 0 = n j*(C.B 0 0*P j.castSucc 0) := by
      simpa only [headDiag,hz,zero_mul,add_zero] using prim 0 j
    have clk₁ : P 1 0 = x 0*P 0 0 := headClock 0
    have clk₂ : P 2 0 = x 0*P 1 0 := headClock 1
    have prim₁ : P 1 0 = 2*(C.B 0 0*P 0 0) := headPrimitive 0
    have prim₂ : P 2 0 = 3*(C.B 0 0*P 1 0) := headPrimitive 1
    have a₁ : x 0 = 2*C.B 0 0 := mul_right_cancel₀ (firstNZ 0 hz)
      (by rw [←clk₁,prim₁,mul_assoc])
    have a₂ : x 0 = 3*C.B 0 0 := mul_right_cancel₀ (clk₁ ▸ mul_ne_zero tNZ (firstNZ 0 hz))
      (by rw [←clk₂,prim₂,mul_assoc])
    exact tNZ (by linear_combination 3*a₁-2*a₂)
  let v (i : Fin 6) := u i / u 0
  let w₁ (j : Fin 6) := u 0 * w j
  let a₁ (j : Fin 6) := u 0 * a j
  have prod (i : Fin 6) (t : K) : v i*(u 0*t) = u i*t := by
    rw [←mul_assoc,show v i*u 0 = u i from div_mul_cancel₀ _ headNZ]
  have v0 : v 0 = 1 := div_self headNZ
  have clk₁ (i j : Fin 6) : P j.succ i = x i*P j.castSucc i+v i*w₁ j := by
    rw [clk,show v i*w₁ j = u i*w j from prod _ _]
  have prim₁ (i j : Fin 6) :
      P j.succ i = n j*((∑ l, C.B i l * P j.castSucc l)+v i*a₁ j) := by
    rw [prim,show v i*a₁ j = u i*a j from prod _ _]
  refine ⟨v,w₁,a₁,v0,clk₁,prim₁,?_,?_⟩
  · intro i j
    have c₀ := clk₁ 0 j
    have p₀ := prim₁ 0 j
    rw [v0,one_mul] at c₀
    rw [v0,one_mul,headDiag] at p₀
    linear_combination clk₁ i j-prim₁ i j-v i*c₀+v i*p₀
  · intro i hi zx
    have zx' : x i = 0 := zx
    have ui : u i ≠ 0 := fun e => firstNZ i e (by simpa only [zx',e,zero_mul,add_zero] using anchor i)
    refine mul_ne_zero ?_ (div_ne_zero ui headNZ)
    intro z0
    have z0' : x 0 = 0 := z0
    have col : (fun j : Fin 6 => P j.castSucc 0) =
        (u 0/u i) • (fun j : Fin 6 => P j.castSucc i) := by
      have eqmul (q : K) : u 0*q = (u 0/u i)*(u i*q) := by
        rw [←mul_assoc,div_mul_cancel₀ _ ui]
      funext j
      change P j.castSucc 0 = u 0/u i*P j.castSucc i
      refine Fin.cases ?_ (fun j => ?_) j
      · change P 0 0 = u 0/u i*P 0 i
        rw [anchor 0,anchor i,z0',zx',zero_mul,zero_mul,zero_add,zero_add]
        exact eqmul _
      · rw [Fin.castSucc_succ,clk,clk i j.castSucc,z0',zx',zero_mul,zero_mul,zero_add,zero_add]
        exact eqmul _
    apply (linearIndependent_iff_notMem_span.mp C.independent) 0
    change (fun j : Fin 6 => P j.castSucc 0) ∈ _
    rw [col]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,⟨Set.mem_univ _,hi⟩,rfl⟩)

end RKResearch.Certified.Graded.Chronological
