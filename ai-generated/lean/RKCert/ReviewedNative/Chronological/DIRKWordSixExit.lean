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

/-- The same rank-one exit acts on both operators of a paid scan
with at least two inputs. The raw anchor is a column, not a scalar
or a physical origin condition. The last column is only an output. -/
theorem common_exit_of_paid_scan {s p m : ℕ}
    (U V : Submodule K (Stages K (s+1))) (inc : U ≤ V)
    (cap : finrank K V ≤ finrank K U+1)
    (T : Stages K (s+1) →ₗ[K] Stages K (s+1)) (c : Stages K (s+1))
    (clT : U ≤ V.comap T) (clZ : U ≤ V.comap (diag c))
    (h : Fin (m+3) → Stages K (s+1)) (base : Stages K (s+1))
    (rawAnchor : h 0 = c*base)
    (rawClock : ∀ j : Fin (m+2), h j.succ = c*h j.castSucc)
    (paid : ∀ j : Fin (m+2), ((j.val+2 : ℕ) : K) • T (h j.castSucc)-h j.succ ∈ V)
    (units : ∀ n : ℕ, 0 < n → n ≤ p → (n : K) ≠ 0) (hp : m+3 ≤ p) :
    let f (j : Fin (m+3)) := normalize U (h j)
    ∀ C : WeakRowCompression (d:=m+1) (fun j => f j.castSucc) ((normalize U).comp T),
      let P (j : Fin (m+3)) (i : Fin (m+2)) := f j (C.label i)
      let x (i : Fin (m+2)) := c (C.label i)
      let n (j : Fin (m+2)) : K := ((j.val+2 : ℕ) : K)
      ∃ u w a : Fin (m+2) → K, u 0 = 1 ∧
        (∀ i j, P j.succ i = x i * P j.castSucc i + u i*w j) ∧
        (∀ i j, P j.succ i = n j*((∑ l, C.B i l * P j.castSucc l) + u i*a j)) ∧
        (∀ i j, n j*((∑ l, C.B i l * P j.castSucc l) - u i*C.B 0 0*P j.castSucc 0) =
          x i*P j.castSucc i-x 0*u i*P j.castSucc 0) ∧
        (∀ i ≠ 0, x i = 0 → x 0*u i ≠ 0) ∧
        (∀ i j, x i = 0 → x j = 0 → i = j) := by
  let N := normalize U
  let Z := LinearMap.mulLeft K c
  let f (j : Fin (m+3)) := N (h j)
  dsimp only
  intro C
  let P (j : Fin (m+3)) (i : Fin (m+2)) := f j (C.label i)
  let x (i : Fin (m+2)) := c (C.label i)
  let n (j : Fin (m+2)) : K := ((j.val+2 : ℕ) : K)
  let R : Stages K (s+1) →ₗ[K] Stages K (m+2) :=
    LinearMap.pi fun i => LinearMap.proj (C.label i)
  let W₀ := V.map N
  let W := W₀.map R
  have small : finrank K W ≤ 1 := by
    have lc : finrank K W ≤ finrank K W₀ := Submodule.finrank_map_le _ _
    have eq : finrank K W₀ + finrank K U = finrank K V := finrank_map_normalize_add inc
    omega
  obtain ⟨u,line⟩ := line_of_finrank_le_one small
  have clockW (j : Fin (m+2)) :
      R (f j.succ - Z (f j.castSucc)) ∈ W := by
    have raw : h j.succ - Z (h j.castSucc) ∈ V := by
      change h j.succ-c*h j.castSucc ∈ V
      rw [←rawClock j,sub_self]
      exact V.zero_mem
    have z := normalize_transport clZ raw
    rw [normalize_on_diag] at z
    exact Submodule.mem_map_of_mem z
  have primitiveW (j : Fin (m+2)) :
      R (f j.succ - (n j) • N (T (f j.castSucc))) ∈ W := by
    have pg : U ≤ V.comap ((n j) • T) := fun v hv => V.smul_mem _ (clT hv)
    have raw := V.neg_mem (paid j)
    rw [neg_sub] at raw
    have z := normalize_transport pg (v := h j.castSucc) (w := h j.succ) raw
    simp only [LinearMap.smul_apply, map_smul] at z
    exact Submodule.mem_map_of_mem z
  choose w hw using fun j => line _ (clockW j)
  choose a₀ ha₀ using fun j => line _ (primitiveW j)
  let a (j : Fin (m+2)) := a₀ j / n j
  have nzN (j : Fin (m+2)) : n j ≠ 0 :=
    units _ (by omega) (by have := j.isLt; omega)
  have clk (i j : Fin (m+2)) : P j.succ i = x i*P j.castSucc i+u i*w j := by
    have eq := congrFun (hw j) i
    change P j.succ i - x i*P j.castSucc i = w j*u i at eq
    exact eq_add_of_sub_eq (by simpa only [mul_comm (w j)] using eq) |>.trans (add_comm _ _)
  have prim (i j : Fin (m+2)) :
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
  have anchorW : R (f 0-Z (N base)) ∈ W := by
    have raw : h 0-Z base ∈ V := by
      change h 0-c*base ∈ V
      rw [rawAnchor,sub_self]
      exact V.zero_mem
    have eq := normalize_transport clZ raw
    rw [normalize_on_diag] at eq
    exact Submodule.mem_map_of_mem eq
  obtain ⟨β,hβ⟩ := line _ anchorW
  have anchor (i : Fin (m+2)) : P 0 i = x i*(N base) (C.label i)+u i*β := by
    have e := congrFun hβ i
    change P 0 i-x i*(N base) (C.label i)=β*u i at e
    exact eq_add_of_sub_eq e |>.trans (by rw [add_comm, mul_comm β])
  have firstNZ (i : Fin (m+2)) (ui : u i = 0) : P 0 i ≠ 0 := by
    intro zero
    apply C.independent.ne_zero i
    funext j
    change P j.castSucc i = 0
    induction j using Fin.induction with
    | zero => exact zero
    | succ j ih =>
      rw [Fin.castSucc_succ, clk, ih, ui, mul_zero, zero_mul, add_zero]
  have headDiag (j : Fin (m+2)) :
      (∑ l, C.B 0 l*P j.castSucc l) = C.B 0 0*P j.castSucc 0 := by
    rw [Finset.sum_eq_single (0 : Fin (m+2))]
    · intro l _ ln
      rw [C.weak 0 l (Fin.pos_iff_ne_zero.mpr ln), zero_mul]
    · simp
  have headNZ : u 0 ≠ 0 := by
    intro hz
    have tNZ : x 0 ≠ 0 := fun tx => firstNZ 0 hz (by simpa only [tx,hz,zero_mul,add_zero] using anchor 0)
    have headClock (j : Fin (m+2)) : P j.succ 0 = x 0*P j.castSucc 0 := by
      simpa only [hz,zero_mul,add_zero] using clk 0 j
    have headPrimitive (j : Fin (m+2)) : P j.succ 0 = n j*(C.B 0 0*P j.castSucc 0) := by
      simpa only [headDiag,hz,zero_mul,add_zero] using prim 0 j
    let j : Fin (m+2) := (0 : Fin (m+1)).succ
    have clk₁ : P j.castSucc 0 = x 0*P 0 0 := headClock 0
    have clk₂ : P j.succ 0 = x 0*P j.castSucc 0 := headClock j
    have prim₁ : P j.castSucc 0 = 2*(C.B 0 0*P 0 0) := headPrimitive 0
    have prim₂ : P j.succ 0 = 3*(C.B 0 0*P j.castSucc 0) := headPrimitive j
    have a₁ : x 0 = 2*C.B 0 0 := mul_right_cancel₀ (firstNZ 0 hz)
      (by rw [←clk₁,prim₁,mul_assoc])
    have a₂ : x 0 = 3*C.B 0 0 := mul_right_cancel₀ (clk₁ ▸ mul_ne_zero tNZ (firstNZ 0 hz))
      (by rw [←clk₂,prim₂,mul_assoc])
    exact tNZ (by linear_combination 3*a₁-2*a₂)
  let v (i : Fin (m+2)) := u i / u 0
  let w₁ (j : Fin (m+2)) := u 0 * w j
  let a₁ (j : Fin (m+2)) := u 0 * a j
  have prod (i : Fin (m+2)) (t : K) : v i*(u 0*t) = u i*t := by
    rw [←mul_assoc,show v i*u 0 = u i from div_mul_cancel₀ _ headNZ]
  have v0 : v 0 = 1 := div_self headNZ
  have clk₁ (i j : Fin (m+2)) : P j.succ i = x i*P j.castSucc i+v i*w₁ j := by
    rw [clk,show v i*w₁ j = u i*w j from prod _ _]
  have prim₁ (i j : Fin (m+2)) :
      P j.succ i = n j*((∑ l, C.B i l * P j.castSucc l)+v i*a₁ j) := by
    rw [prim,show v i*a₁ j = u i*a j from prod _ _]
  have zeroLive (i : Fin (m+2)) (xi : x i = 0) : u i ≠ 0 := fun e =>
    firstNZ i e (by simpa only [xi,e,zero_mul,add_zero] using anchor i)
  have unique (i j : Fin (m+2)) (xi : x i = 0) (xj : x j = 0) : i = j := by
    by_contra ij
    have uj := zeroLive j xj
    have col : (fun k : Fin (m+2) => P k.castSucc i) =
        (u i/u j) • (fun k : Fin (m+2) => P k.castSucc j) := by
      have eqmul (q : K) : u i*q = (u i/u j)*(u j*q) := by
        rw [←mul_assoc,div_mul_cancel₀ _ uj]
      funext k
      change P k.castSucc i = u i/u j*P k.castSucc j
      refine Fin.cases ?_ (fun k => ?_) k
      · change P 0 i = u i/u j*P 0 j
        rw [anchor i,anchor j,xi,xj,zero_mul,zero_mul,zero_add,zero_add]
        exact eqmul _
      · rw [Fin.castSucc_succ,clk,clk j k.castSucc,xi,xj,zero_mul,zero_mul,zero_add,zero_add]
        exact eqmul _
    apply (linearIndependent_iff_notMem_span.mp C.independent) i
    change (fun k : Fin (m+2) => P k.castSucc i) ∈ _
    rw [col]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,⟨Set.mem_univ _,Ne.symm ij⟩,rfl⟩)
  refine ⟨v,w₁,a₁,v0,clk₁,prim₁,?_,?_,unique⟩
  · intro i j
    have c₀ := clk₁ 0 j
    have p₀ := prim₁ 0 j
    rw [v0,one_mul] at c₀
    rw [v0,one_mul,headDiag] at p₀
    linear_combination clk₁ i j-prim₁ i j-v i*c₀+v i*p₀
  · intro i hi zi
    have xi : x i = 0 := zi
    exact mul_ne_zero (fun x0 => hi (unique i 0 xi x0)) (div_ne_zero (zeroLive i xi) headNZ)

/-- The six-input specialization retains its original interface. -/
theorem six_common_exit_of_paid_scan {s p : ℕ}
    (U V : Submodule K (Stages K (s+1))) (inc : U ≤ V)
    (cap : finrank K V ≤ finrank K U+1)
    (T : Stages K (s+1) →ₗ[K] Stages K (s+1)) (c : Stages K (s+1))
    (clT : U ≤ V.comap T) (clZ : U ≤ V.comap (diag c))
    (h : Fin 7 → Stages K (s+1)) (base : Stages K (s+1))
    (rawAnchor : h 0 = c*base)
    (rawClock : ∀ j : Fin 6, h j.succ = c*h j.castSucc)
    (paid : ∀ j : Fin 6, ((j.val+2 : ℕ) : K) • T (h j.castSucc)-h j.succ ∈ V)
    (units : ∀ n : ℕ, 0 < n → n ≤ p → (n : K) ≠ 0) (hp : 7 ≤ p) :
    let f (j : Fin 7) := normalize U (h j)
    ∀ C : WeakRowCompression (d:=5) (fun j => f j.castSucc) ((normalize U).comp T),
      let P (j : Fin 7) (i : Fin 6) := f j (C.label i)
      let x (i : Fin 6) := c (C.label i)
      let n (j : Fin 6) : K := ((j.val+2 : ℕ) : K)
      ∃ u w a : Fin 6 → K, u 0 = 1 ∧
        (∀ i j, P j.succ i = x i * P j.castSucc i + u i*w j) ∧
        (∀ i j, P j.succ i = n j*((∑ l, C.B i l * P j.castSucc l) + u i*a j)) ∧
        (∀ i j, n j*((∑ l, C.B i l * P j.castSucc l) - u i*C.B 0 0*P j.castSucc 0) =
          x i*P j.castSucc i-x 0*u i*P j.castSucc 0) ∧
        (∀ i ≠ 0, x i = 0 → x 0*u i ≠ 0) ∧
        (∀ i j, x i = 0 → x j = 0 → i = j) :=
  common_exit_of_paid_scan (m:=4) U V inc cap T c clT clZ h base rawAnchor rawClock paid units hp

/-- The native forward bank is a specialization of the common exit,
with the constant-one column as anchor. -/
theorem forward_word_six_common_exit_with_unique_clock {s p : ℕ}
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
        (∀ i ≠ 0, x i = 0 → x 0*u i ≠ 0) ∧
        (∀ i j, x i = 0 → x j = 0 → i = j) := by
  let U := acWordZeroSpace A 6
  let V := acWordZeroSpace A 7
  let c := nodes A
  let h (j : Fin 7) := c ^ (j.val+1)
  dsimp only
  intro C
  have paid (j : Fin 6) :
      ((j.val+2 : ℕ) : K) • mat A (h j.castSucc)-h j.succ ∈ V :=
    acWordZeroSpace_mono A (by have := j.isLt; omega)
      (monomialStageDefect_mem_acWordZeroSpace A (j.val+1))
  have clock (j : Fin 6) : h j.succ = c*h j.castSucc := pow_succ' _ _
  have anchor : h 0 = c*(1 : Stages K (s+1)) := by change c^(0+1)=c*1; simp
  have units (n : ℕ) (pos : 0 < n) (bound : n ≤ p) : (n : K) ≠ 0 :=
    (ho.hasQuadratureOrder.isUnit pos bound).ne_zero
  exact six_common_exit_of_paid_scan U V
    (acWordZeroSpace_mono A (by decide)) cap (mat A) c
    (mat_acWordZeroSpace ho 6 hp) (diag_acWordZeroSpace A 6) h 1 anchor clock paid units hp C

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
  dsimp only
  intro C
  obtain ⟨u,w,a,u0,clock,prim,center,guard,_⟩ :=
    forward_word_six_common_exit_with_unique_clock ho hp cap C
  exact ⟨u,w,a,u0,clock,prim,center,guard⟩

end RKResearch.Certified.Graded.Chronological
