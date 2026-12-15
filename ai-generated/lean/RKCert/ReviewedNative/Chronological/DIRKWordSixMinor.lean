module

public import RKCert.ReviewedNative.Chronological.Compression
public import RKCert.ReviewedNative.ACWordSeparation
public import RKCert.ReviewedNative.ChangeCoefficients
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Lean.Elab.Tactic.Omega

public section

namespace RKResearch.Certified.Graded.Chronological

open Module RKResearch
open scoped BigOperators Matrix

variable {K : Type*} [Field K]

/-- Five paid first-row error columns factor through a quotient of
dimension at most three. Their common annihilator also kills the
literal four-column replacement used in the six-input affine charts. -/
private theorem six_head_minor_singular_of_low_grade_reads
    {E : Type*} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (V : Submodule K E) (dim : finrank K E ≤ finrank K V + 3)
    (seed : Fin 4 → E) (read : Fin 5 → E →ₗ[K] K) (kills : ∀ j, V ≤ (read j).ker)
    {p : ℕ} (units : ∀ n : ℕ, 0 < n → n ≤ p → (n : K) ≠ 0) (pay : 6 ≤ p)
    (s : Fin 6 → K) (t d : K) :
    let n (i : Fin 4) : K := ((i.val+2 : ℕ) : K)
    let m (i : Fin 4) : K := ((i.val+3 : ℕ) : K)
    let a (i : Fin 4) := s i.castSucc.castSucc
    let b (i : Fin 4) := s i.succ.castSucc
    let c (i : Fin 4) := s i.succ.succ
    (∀ (i : Fin 4) (j : Fin 5), read j (seed i) =
      ![b i-t*a i, b i/n i-d*a i, c i/m i-d*b i,
        c i/n i-t*(b i/n i), c i/(n i*m i)-d*(b i/n i)] j) →
    (Matrix.of fun i =>
      ![b i-t*a i, b i/n i, c i/m i, c i/(((i.val+2)*(i.val+3) : ℕ) : K)]).det = 0 := by
  dsimp only
  intro literal
  let n (i : Fin 4) : K := ((i.val+2 : ℕ) : K)
  let m (i : Fin 4) : K := ((i.val+3 : ℕ) : K)
  let a (i : Fin 4) := s i.castSucc.castSucc
  let b (i : Fin 4) := s i.succ.castSucc
  let c (i : Fin 4) := s i.succ.succ
  let f := V.mkQ.comp (Fintype.linearCombination K seed)
  have cap : finrank K (E ⧸ V) ≤ 3 := by
    have := V.finrank_quotient_add_finrank
    omega
  obtain ⟨weights, weightsNZ, zero⟩ : ∃ w, w ≠ 0 ∧ f w = 0 := by
    by_contra! all
    have inj := (injective_iff_map_eq_zero f).2 (fun w hz => by
      by_contra nz
      exact all w nz hz)
    have lower := LinearMap.finrank_le_finrank_of_injective inj
    rw [Module.finrank_fin_fun] at lower
    omega
  have within : Fintype.linearCombination K seed weights ∈ V :=
    (Submodule.Quotient.mk_eq_zero V).mp zero
  let test : (Fin 4 → K) →ₗ[K] K := ∑ i, weights i • LinearMap.proj i
  have readTest (v : Fin 4 → K) : test v = ∑ i, weights i * v i := by
    simp [test, LinearMap.sum_apply, smul_eq_mul]
  let ma (i : Fin 4) := b i / n i
  let mb (i : Fin 4) := c i / m i
  let mc (i : Fin 4) := c i / n i
  let md (i : Fin 4) := c i / (n i*m i)
  let W := b - t • a
  let A := ma - d • a
  let B := mb - d • b
  let C := mc - t • ma
  let D := md - d • ma
  have old (j : Fin 5) : test (![W,A,B,C,D] j) = 0 := by
    rw [readTest]
    have z : read j (Fintype.linearCombination K seed weights) = 0 := kills j within
    simp only [Fintype.linearCombination_apply, map_sum, map_smul, smul_eq_mul] at z
    convert z using 1
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    rw [literal i j]
    fin_cases j <;> rfl
  have first : test b = t*test a := by simpa [W, sub_eq_zero] using old 0
  have left : test ma = d*test a := by simpa [A, sub_eq_zero] using old 1
  have right : test mb = d*test b := by simpa [B, sub_eq_zero] using old 2
  have top : test mc = t*test ma := by simpa [C, sub_eq_zero] using old 3
  have bottom : test md = d*test ma := by simpa [D, sub_eq_zero] using old 4
  have commutator : mc - mb = md := by
    funext i
    have ni : n i ≠ 0 := units _ (by omega) (by have := i.isLt; omega)
    have mi : m i ≠ 0 := units _ (by omega) (by have := i.isLt; omega)
    have succ : m i = n i + 1 := by simp [m, n, Nat.cast_add]; ring
    change c i/n i-c i/m i = c i/(n i*m i)
    field_simp [ni, mi]
    rw [succ]
    ring
  have e : test mc-test mb = test md := by rw [← map_sub, commutator]
  rw [top, right, bottom, left, first] at e
  have twice : d*(d*test a) = 0 := by linear_combination -e
  have vanish : d*test a = 0 :=
    (mul_eq_zero.mp twice).elim (fun z => by simp [z]) id
  have maZero := left.trans vanish
  have mbZero : test mb = 0 := by
    rw [right, first, ← mul_assoc, mul_comm d t, mul_assoc, vanish, mul_zero]
  have mdZero : test md = 0 := by rw [bottom, maZero, mul_zero]
  let M : Matrix (Fin 4) (Fin 4) K := Matrix.of fun i => ![W i, ma i, mb i, md i]
  have sing : M.det = 0 := by
    apply Matrix.det_eq_zero_of_not_linearIndependent_rows
    intro independent
    have inj := linearIndependent_iff_injective_fintypeLinearCombination.mp independent
    apply weightsNZ
    apply inj
    rw [map_zero]
    funext j
    change (∑ i, weights i * M i j) = 0
    rw [← readTest]
    fin_cases j
    · exact old 0
    · exact maZero
    · exact mbZero
    · exact mdZero
  simpa only [M, W, ma, mb, md, n, m, a, b, c, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Nat.cast_mul] using sing

private theorem lift_zero_through_first_nonpivot
    (U : Submodule K (Stages K s)) (v : Stages K s) (i : Fin s)
    (notPivot : i ∉ pivots (K := K) (coordinateRows U))
    (before : ∀ j, j < i → v j = 0) :
    ∀ j ≤ i, (liftDefect U v : Stages K s) j = 0 := by
  let e := v i • Pi.single i (1 : K)
  have normE : normalize U e = e := by
    apply normalize_of_zero_pivots
    intro l
    have ne : l.val ≠ i := fun eq => notPivot (eq ▸ l.property)
    simp [e, Pi.single_eq_of_ne ne]
  have through (j : Fin s) (hj : j ≤ i) : (v-e) j = 0 := by
    rcases hj.lt_or_eq with lt | rfl
    · have ne : j ≠ i := lt.ne
      simp [e, before j lt, Pi.single_eq_of_ne ne]
    · simp [e]
  intro j hj
  have norm := normalize_prefix_zero U (v-e) j (fun k hk => through k (hk.trans hj))
  rw [map_sub, normE, Pi.sub_apply] at norm
  have eq : normalize U v j = v j := (sub_eq_zero.mp norm).trans (sub_eq_zero.mp (through j hj)).symm
  rw [normalize_apply, Pi.sub_apply, sub_eq_self] at eq
  exact eq

/-- The primitive advance of an interpolant can be read at the
first nonpivot position using the original paid primitive advance.
The prefix-read hypothesis is independent of the choice of functional. -/
private theorem read_of_paid_lift_advance {U V : Submodule K (Stages K s)} (inc : V ≤ U)
    (T : Stages K s →ₗ[K] Stages K s) (causal : WeakCausal T)
    (read : Stages K s →ₗ[K] K) (i : Fin s)
    (notPivot : i ∉ pivots (K := K) (coordinateRows U))
    (localRead : ∀ v : Stages K s, (∀ j ≤ i, v j = 0) → read v = 0)
    (kills : V ≤ read.ker) {f g : Stages K s} {a : K}
    (before : ∀ j, j < i → normalize U f j = 0)
    (paid : T f - a • g ∈ V) :
    let I := U.subtype.comp (liftDefect U)
    read (I (T (I f))) = a * read (I g) := by
  let I := U.subtype.comp (liftDefect U)
  have literal : I (T f-a • g) = T f-a • g := by
    change (liftDefect U (T f-a • g) : Stages K s) = T f-a • g
    rw [liftDefect_of_mem U (inc paid)]
  have ordinary : read (I (T f)) = a*read (I g) := by
    have z : read (I (T f-a • g)) = 0 := by rw [literal]; exact kills paid
    simpa only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] using z
  have hidden : read (I (T (normalize U f))) = 0 :=
    localRead _ (lift_zero_through_first_nonpivot U _ i notPivot
      (fun j hj => causal j _ (fun k hk => before k (hk.trans_lt hj))))
  have dec : f = I f + normalize U f := by
    rw [normalize_apply]
    change f = (liftDefect U f : Stages K s) + (f-liftDefect U f)
    abel
  have eq := congrArg (fun v => read (I (T v))) dec
  change read (I (T f)) = read (I (T (I f+normalize U f))) at eq
  rw [map_add, map_add, map_add, hidden, add_zero] at eq
  exact eq.symm.trans ordinary

/-- A six-input causal bank supplies the five quotient reads that make
the literal first-row minor singular. The two scalar read equations
are on the original errors, prior to the rank-preserving replacement. -/
private theorem six_head_minor_singular_of_causal_lifts {s p : ℕ}
    (A B U : Submodule K (Stages K s)) (incAB : A ≤ B) (incBU : B ≤ U)
    (dim : finrank K U ≤ finrank K A + 3 ∨ finrank K U ≤ finrank K B + 1)
    (T : Stages K s →ₗ[K] Stages K s) (causal : WeakCausal T) (z : Stages K s)
    (tAB : A ≤ B.comap T) (zAB : A ≤ B.comap (LinearMap.mulLeft K z))
    (tBU : B ≤ U.comap T) (zBU : B ≤ U.comap (LinearMap.mulLeft K z))
    (i : Fin s) (notPivot : i ∉ pivots (K := K) (coordinateRows U))
    (rho : K) (f : Fin 6 → Stages K s)
    (before : ∀ (j : Fin 4) k, k < i → normalize U (f j.castSucc.castSucc) k = 0)
    (clock : ∀ j : Fin 4, f j.succ.castSucc = z * f j.castSucc.castSucc)
    (primitive : ∀ j : Fin 4, T (f j.castSucc.castSucc) -
      (((j.val+2 : ℕ) : K)⁻¹) • f j.succ.castSucc ∈ B)
    (units : ∀ n : ℕ, 0 < n → n ≤ p → (n : K) ≠ 0) (pay : 6 ≤ p)
    (a : Fin 6 → K) (t d : K) :
    let I := U.subtype.comp (liftDefect U)
    let read (L : Stages K s →ₗ[K] Stages K s) :=
      rho • ((LinearMap.proj i).comp ((normalize U).comp L))
    (∀ k : Fin 5, read (LinearMap.mulLeft K z) (I (f k.castSucc)) = a k.succ-t*a k.castSucc) →
    (∀ k : Fin 5, read T (I (f k.castSucc)) = a k.succ/((k.val+2 : ℕ) : K)-d*a k.castSucc) →
    (Matrix.of fun j : Fin 4 =>
      ![a j.succ.castSucc-t*a j.castSucc.castSucc,
        a j.succ.castSucc/((j.val+2 : ℕ) : K),
        a j.succ.succ/((j.val+3 : ℕ) : K),
        a j.succ.succ/(((j.val+2)*(j.val+3) : ℕ) : K)]).det = 0 := by
  dsimp only
  intro clockRead primitiveRead
  let I := U.subtype.comp (liftDefect U)
  let Z := LinearMap.mulLeft K z
  let readStage (L : Stages K s →ₗ[K] Stages K s) :=
    rho • ((LinearMap.proj i).comp ((normalize U).comp L))
  let w := readStage Z
  let a₁ := readStage T
  let IZ := (liftDefect U).comp (Z.comp U.subtype)
  let IT := (liftDefect U).comp (T.comp U.subtype)
  let forms : Fin 5 → U →ₗ[K] K :=
    ![w.comp U.subtype, a₁.comp U.subtype, a₁.comp (U.subtype.comp IZ),
      w.comp (U.subtype.comp IT), a₁.comp (U.subtype.comp IT)]
  have diagonalCausal : WeakCausal Z := by
    intro j v hz
    change z j * v j = 0
    rw [hz j le_rfl, mul_zero]
  have localRead (L) (causalL : WeakCausal L) (v : Stages K s) (hv : ∀ j ≤ i, v j = 0) :
      readStage L v = 0 := by
    change rho * normalize U (L v) i = 0
    rw [show normalize U (L v) i = 0 from normalize_comp_weak U causalL i v hv, mul_zero]
  have readZero {L} (cl : B ≤ U.comap L) {v} (hv : v ∈ B) : readStage L v = 0 := by
    have zero : normalize U (L v) = 0 :=
      LinearMap.mem_ker.mp ((normalize_ker U).symm ▸ cl hv)
    change rho * normalize U (L v) i = 0
    rw [zero, Pi.zero_apply, mul_zero]
  have shiftedZero {L S : Stages K s →ₗ[K] Stages K s} (cl : B ≤ U.comap L) (cs : A ≤ B.comap S) {v} (hv : v ∈ A) :
      readStage L (I (S v)) = 0 := by
    change readStage L (liftDefect U (S v) : Stages K s) = 0
    rw [liftDefect_of_mem U (incBU (cs hv))]
    exact readZero cl (cs hv)
  obtain ⟨V,vdim,kills⟩ :
      ∃ V : Submodule K U, finrank K U ≤ finrank K V+3 ∧ ∀ j : Fin 5, V ≤ (forms j).ker := by
    rcases dim with twoGrade | adjacent
    · let V := A.comap U.subtype
      refine ⟨V,?_,?_⟩
      · change finrank K U ≤ finrank K (A.comap U.subtype)+3
        rw [(Submodule.comapSubtypeEquivOfLe (incAB.trans incBU)).finrank_eq]
        exact twoGrade
      · intro j v hv
        have av : (v : Stages K s) ∈ A := hv
        fin_cases j
        · exact readZero zBU (incAB av)
        · exact readZero tBU (incAB av)
        · exact shiftedZero tBU zAB av
        · exact shiftedZero zBU tAB av
        · exact shiftedZero tBU tAB av
    · let B₀ := B.comap U.subtype
      let Q := U ⧸ B₀
      let q := B₀.mkQ
      let F : U →ₗ[K] Q × Q × Q := q.prod ((q.comp IZ).prod (q.comp IT))
      refine ⟨F.ker,?_,?_⟩
      · have br : finrank K B₀ = finrank K B :=
          (Submodule.comapSubtypeEquivOfLe incBU).finrank_eq
        have rq : finrank K Q + finrank K B₀ = finrank K U :=
          B₀.finrank_quotient_add_finrank
        have qr : finrank K Q ≤ 1 := by omega
        have rankF : finrank K F.range ≤ 3 := by
          refine (Submodule.finrank_le F.range).trans ?_
          simp only [Module.finrank_prod]
          omega
        have eq := F.finrank_range_add_finrank_ker
        omega
      · intro j v hv
        have z : (q v,q (IZ v),q (IT v)) = (0,0,0) := LinearMap.mem_ker.mp hv
        have b (v : U) (h : q v = 0) : (v : Stages K s) ∈ B :=
          (Submodule.Quotient.mk_eq_zero B₀).mp h
        have h₀ := b v (congrArg Prod.fst z)
        have h₁ := b (IZ v) (congrArg (fun y => y.2.1) z)
        have h₂ := b (IT v) (congrArg (fun y => y.2.2) z)
        fin_cases j
        · exact readZero zBU h₀
        · exact readZero tBU h₀
        · exact readZero tBU h₁
        · exact readZero zBU h₂
        · exact readZero tBU h₂
  let seed (j : Fin 4) := liftDefect U (f j.castSucc.castSucc)
  have diagonalLift (j : Fin 4) : IZ (seed j) = liftDefect U (f j.succ.castSucc) := by
    apply (evalAtPivotsEquiv (coordinateRows U) (coordinateRows_separates U)).injective
    funext l
    change (liftDefect U (Z (seed j : Stages K s)) : Stages K s) l.val =
      (liftDefect U (f j.succ.castSucc) : Stages K s) l.val
    rw [liftDefect_pivot, liftDefect_pivot]
    change z l.val * (liftDefect U (f j.castSucc.castSucc) : Stages K s) l.val = f j.succ.castSucc l.val
    rw [liftDefect_pivot, clock j]
    rfl
  have literal (j : Fin 4) (k : Fin 5) :
      forms k (seed j) =
        ![a j.succ.castSucc-t*a j.castSucc.castSucc,
          a j.succ.castSucc/((j.val+2 : ℕ) : K)-d*a j.castSucc.castSucc,
          a j.succ.succ/((j.val+3 : ℕ) : K)-d*a j.succ.castSucc,
          a j.succ.succ/((j.val+2 : ℕ) : K)-t*(a j.succ.castSucc/((j.val+2 : ℕ) : K)),
          a j.succ.succ/(((j.val+2 : ℕ) : K)*((j.val+3 : ℕ) : K))-
            d*(a j.succ.castSucc/((j.val+2 : ℕ) : K))] k := by
    fin_cases k
    · exact clockRead j.castSucc
    · exact primitiveRead j.castSucc
    · change a₁ (IZ (seed j) : Stages K s) = _
      rw [diagonalLift]
      exact primitiveRead j.succ
    · change w (IT (seed j) : Stages K s) = _
      have step := read_of_paid_lift_advance incBU T causal w i notPivot
        (localRead Z diagonalCausal) (fun _ hv => readZero zBU hv) (before j) (primitive j)
      change w (IT (seed j) : Stages K s) = _ at step
      rw [step]
      change (((j.val+2 : ℕ) : K)⁻¹) * w (I (f j.succ.castSucc)) = _
      rw [show w (I (f j.succ.castSucc)) = a j.succ.succ-t*a j.succ.castSucc from clockRead j.succ]
      change _ = a j.succ.succ/((j.val+2 : ℕ) : K)-t*(a j.succ.castSucc/((j.val+2 : ℕ) : K))
      simp only [div_eq_mul_inv]
      ring
    · change a₁ (IT (seed j) : Stages K s) = _
      have step := read_of_paid_lift_advance incBU T causal a₁ i notPivot
        (localRead T causal) (fun _ hv => readZero tBU hv) (before j) (primitive j)
      change a₁ (IT (seed j) : Stages K s) = _ at step
      rw [step]
      change (((j.val+2 : ℕ) : K)⁻¹) * a₁ (I (f j.succ.castSucc)) = _
      rw [show a₁ (I (f j.succ.castSucc)) = a j.succ.succ/((j.val+3 : ℕ) : K)-d*a j.succ.castSucc
        from primitiveRead j.succ]
      change _ = a j.succ.succ/(((j.val+2 : ℕ) : K)*((j.val+3 : ℕ) : K))-
        d*(a j.succ.castSucc/((j.val+2 : ℕ) : K))
      simp only [div_eq_mul_inv, mul_inv]
      ring
  exact six_head_minor_singular_of_low_grade_reads V vdim seed forms kills units pay a t d literal


/-- Closing the minor at the first live physical input row does not
need a rank-one exit, residual-line normalization, or zero exclusions. -/
private theorem six_head_minor_singular_of_paid_bank {s p : ℕ}
    (A B U : Submodule K (Stages K s)) (incAB : A ≤ B) (incBU : B ≤ U)
    (dim : finrank K U ≤ finrank K A + 3 ∨ finrank K U ≤ finrank K B + 1)
    (T : Stages K s →ₗ[K] Stages K s) (causal : WeakCausal T) (z : Stages K s)
    (tAB : A ≤ B.comap T) (zAB : A ≤ B.comap (LinearMap.mulLeft K z))
    (tBU : B ≤ U.comap T) (zBU : B ≤ U.comap (LinearMap.mulLeft K z))
    (i : Fin s) (f : Fin 6 → Stages K s)
    (before : ∀ j k, k < i → normalize U (f j) k = 0)
    (live : ∃ j, normalize U (f j) i ≠ 0)
    (clock : ∀ j : Fin 5, f j.succ = z * f j.castSucc)
    (paid : ∀ j : Fin 4, T (f j.castSucc.castSucc) -
      (((j.val+2 : ℕ) : K)⁻¹) • f j.succ.castSucc ∈ B)
    (paidEnd : T (f 4) - (6 : K)⁻¹ • f 5 ∈ U)
    (units : ∀ n : ℕ, 0 < n → n ≤ p → (n : K) ≠ 0) (pay : 6 ≤ p) :
    let a (j : Fin 6) := normalize U (f j) i
    (Matrix.of fun j : Fin 4 =>
      ![a j.succ.castSucc-z i*a j.castSucc.castSucc,
        a j.succ.castSucc/((j.val+2 : ℕ) : K),
        a j.succ.succ/((j.val+3 : ℕ) : K),
        a j.succ.succ/(((j.val+2)*(j.val+3) : ℕ) : K)]).det = 0 := by
  let R := normalize U
  let I := U.subtype.comp (liftDefect U)
  let Z := LinearMap.mulLeft K z
  let e : Stages K s := Pi.single i (1 : K)
  let a (j : Fin 6) := R (f j) i
  have np : i ∉ pivots (K := K) (coordinateRows U) := by
    obtain ⟨j,h⟩ := live
    exact fun hp => h (normalize_pivot U (f j) ⟨i,hp⟩)
  have dec (j : Fin 6) : f j = I (f j) + R (f j) := by
    change f j = (liftDefect U (f j) : Stages K s) + (f j-liftDefect U (f j))
    abel
  have refineRead (L : Stages K s →ₗ[K] Stages K s) (lc : WeakCausal L) (j : Fin 6) :
      R (L (f j)) i = R (L (I (f j))) i + L e i * a j := by
    have eh : R (L e) i = L e i := by
      have zLift := lift_zero_through_first_nonpivot U (L e) i np
        (fun k hk => lc _ _ (fun l hl => Pi.single_eq_of_ne (ne_of_lt (hl.trans_lt hk)) _)) _ le_rfl
      change L e i - (liftDefect U (L e) : Stages K s) i = L e i
      rw [zLift, sub_zero]
    have keep : R (L (R (f j))) i = L e i * a j := by
      have zero : R (L (R (f j) - a j • e)) i = 0 := by
        apply normalize_comp_weak U lc i
        intro k hk
        rcases lt_or_eq_of_le hk with h | rfl
        · simp only [Pi.sub_apply, Pi.smul_apply, e,
            Pi.single_eq_of_ne (ne_of_lt h), smul_zero, sub_zero]
          exact before j k h
        · simp [e, a]
      simpa only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        eh, sub_eq_zero, mul_comm] using zero
    conv_lhs => rw [dec j]
    simp only [map_add, Pi.add_apply, keep]
  have zCausal : WeakCausal Z := by
    intro j v zeros
    change z j * v j = 0
    rw [zeros _ le_rfl, mul_zero]
  have clockRead (j : Fin 5) :
      R (Z (I (f j.castSucc))) i = a j.succ-z i*a j.castSucc := by
    have hh := refineRead Z zCausal j.castSucc
    have zk : Z e i = z i := by change z i * e i = z i; simp [e]
    rw [show Z (f j.castSucc) = f j.succ from (clock j).symm, zk] at hh
    exact (eq_sub_of_add_eq hh.symm)
  have primitiveRead (j : Fin 5) :
      R (T (I (f j.castSucc))) i = a j.succ/((j.val+2 : ℕ) : K)-T e i*a j.castSucc := by
    have good : T (f j.castSucc) - (((j.val+2 : ℕ) : K)⁻¹) • f j.succ ∈ U := by
      fin_cases j
      · exact incBU (paid 0)
      · exact incBU (paid 1)
      · exact incBU (paid 2)
      · exact incBU (paid 3)
      · exact paidEnd
    have nz := LinearMap.mem_ker.mp ((normalize_ker U).symm ▸ good)
    have hh : R (T (f j.castSucc)) i = a j.succ/((j.val+2 : ℕ) : K) := by
      have h := congrFun nz i
      simpa only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, a, R,
        Pi.zero_apply, sub_eq_zero, div_eq_mul_inv, mul_comm] using h
    rw [refineRead T causal j.castSucc] at hh
    exact eq_sub_of_add_eq hh
  have result := six_head_minor_singular_of_causal_lifts A B U incAB incBU dim T causal z
    tAB zAB tBU zBU i np 1 f (fun j => before j.castSucc.castSucc)
    (fun j => clock j.castSucc) paid units pay a (z i) (T e i)
  refine result ?_ ?_
  · intro j
    simpa only [LinearMap.smul_apply, one_smul, LinearMap.comp_apply, LinearMap.proj_apply, R, I, Z]
      using clockRead j
  · intro j
    simpa only [LinearMap.smul_apply, one_smul, LinearMap.comp_apply, LinearMap.proj_apply, R, I]
      using primitiveRead j


/-- The first retained row is the first nonzero row of the inputs.
No rank or independence hypotheses beyond the scan's own fields. -/
private theorem first_compressed_input {s : ℕ} {E : Fin 6 → Stages K (s+1)}
    {T : Stages K (s+1) →ₗ[K] Stages K (s+1)}
    (C : WeakRowCompression (d:=5) E T) :
    (∃ j, E j (C.label 0) ≠ 0) ∧ (∀ j k, k < C.label 0 → E j k = 0) := by
  let F := Fintype.linearCombination K E
  let r := rowsOf F
  have noPivot (k) (hk : k < C.label 0) : k ∉ pivots (K:=K) r := by
    intro hp
    have hr : k ∈ Set.range C.label := by rw [C.labels]; exact hp
    obtain ⟨j,rfl⟩ := hr
    exact (not_lt_of_ge (C.label.monotone (Fin.zero_le j))) hk
  constructor
  · by_contra! all
    exact C.independent.ne_zero 0 (funext all)
  · intro j k hk
    have h : r k ∈ earlier (K:=K) r k := by
      by_contra z
      exact noPivot k hk ((mem_pivots r k).mpr z)
    have e : {l | l ∈ pivots (K:=K) r ∧ l < k} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro l hl
      exact noPivot l (hl.2.trans hk) hl.1
    rw [earlier_eq_pivot_span, e, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at h
    have h' := LinearMap.congr_fun h (Pi.single j (1 : K))
    simpa only [r, rowsOf_apply, F, Fintype.linearCombination_apply_single, one_smul,
      LinearMap.zero_apply] using h'

/-- The paid six-input minor depends only on the actual scan and
its three preceding submodules. Either order of the physical stages
can use this statement after reindexing the primitive and the clock. -/
theorem six_head_minor_of_paid_scan {s p : ℕ}
    (L B U : Submodule K (Stages K (s+1))) (incLB : L ≤ B) (incBU : B ≤ U)
    (small : finrank K U ≤ finrank K L+3 ∨ finrank K U ≤ finrank K B+1)
    (T : Stages K (s+1) →ₗ[K] Stages K (s+1)) (weak : WeakCausal T) (z : Stages K (s+1))
    (tLB : L ≤ B.comap T) (zLB : L ≤ B.comap (LinearMap.mulLeft K z))
    (tBU : B ≤ U.comap T) (zBU : B ≤ U.comap (LinearMap.mulLeft K z))
    (f : Fin 6 → Stages K (s+1))
    (C : WeakRowCompression (d:=5) (fun j => normalize U (f j)) ((normalize U).comp T))
    (clock : ∀ j : Fin 5, f j.succ = z*f j.castSucc)
    (paid : ∀ j : Fin 4, T (f j.castSucc.castSucc) -
      (((j.val+2 : ℕ) : K)⁻¹) • f j.succ.castSucc ∈ B)
    (paidEnd : T (f 4) - (6 : K)⁻¹ • f 5 ∈ U)
    (units : ∀ n : ℕ, 0 < n → n ≤ p → (n : K) ≠ 0) (pay : 6 ≤ p) :
    let i := C.label 0
    let a (j : Fin 6) := normalize U (f j) i
    (Matrix.of fun j : Fin 4 =>
      ![a j.succ.castSucc-z i*a j.castSucc.castSucc,
        a j.succ.castSucc/((j.val+2 : ℕ) : K),
        a j.succ.succ/((j.val+3 : ℕ) : K),
        a j.succ.succ/(((j.val+2)*(j.val+3) : ℕ) : K)]).det = 0 := by
  obtain ⟨live,before⟩ := first_compressed_input C
  exact six_head_minor_singular_of_paid_bank L B U incLB incBU small T weak z tLB zLB tBU zBU
    (C.label 0) f before live clock paid paidEnd units pay

/-- The actual forward word data pay the four inputs and final
advance needed to force a singular minor at the first scan label.
Either a two-grade cap of three or an adjacent cap of one pays the rank.
The scan is reused, so no new row-rank hypothesis or Cauchy proof
is needed in this statement. This does not assert a rank-one exit. -/
theorem forward_word_six_greedy_minor_of_dim_caps {s p : ℕ}
    {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1) → K}
    (ha : Matrix.IsLowerTriangular A) (ho : HasACWordOrder p A b) (hp : 6 ≤ p)
    (small : finrank K (acWordZeroSpace A 6) ≤ finrank K (acWordZeroSpace A 4) + 3 ∨
      finrank K (acWordZeroSpace A 6) ≤ finrank K (acWordZeroSpace A 5) + 1) :
    let U := acWordZeroSpace A 6
    let P (j : Fin 6) := normalize U (nodes A ^ (j.val+1))
    ∀ C : WeakRowCompression (d:=5) P ((normalize U).comp (mat A)),
      let i := C.label 0
      (Matrix.of fun j : Fin 4 =>
        ![P j.succ.castSucc i-nodes A i*P j.castSucc.castSucc i,
          P j.succ.castSucc i/((j.val+2 : ℕ) : K),
          P j.succ.succ i/((j.val+3 : ℕ) : K),
          P j.succ.succ i/(((j.val+2)*(j.val+3) : ℕ) : K)]).det = 0 := by
  let F := acWordZeroSpace A
  let c := nodes A
  let f (j : Fin 6) := c ^ (j.val+1)
  dsimp only
  intro C
  have units (n : ℕ) (hn : 0 < n) (hpay : n ≤ p) : (n : K) ≠ 0 :=
    (ho.hasQuadratureOrder.isUnit hn hpay).ne_zero
  have causal : WeakCausal (mat A) := by
    intro i v hz
    change (A *ᵥ v) i = 0
    rw [lowerTriangular_mulVec_pivot ha i v (fun k hk => hz k hk.le), hz _ le_rfl, mul_zero]
  have clock (j : Fin 5) : f j.succ = c * f j.castSucc := by
    change c ^ (j.val+1+1) = c * c ^ (j.val+1)
    exact pow_succ' _ _
  have paid (n : ℕ) (hn : n < p) :
      mat A (c ^ n) - (((n+1 : ℕ) : K)⁻¹) • c ^ (n+1) ∈ F (n+1) := by
    have lm := (F (n+1)).smul_mem (((n+1 : ℕ) : K)⁻¹)
      (monomialStageDefect_mem_acWordZeroSpace A n)
    change (((n+1 : ℕ) : K)⁻¹) •
      (((n+1 : ℕ) : K) • mat A (c ^ n) - c ^ (n+1)) ∈ F (n+1) at lm
    rwa [smul_sub, smul_smul, inv_mul_cancel₀ (units _ (by omega) (by omega)), one_smul] at lm
  exact six_head_minor_of_paid_scan (F 4) (F 5) (F 6)
    (acWordZeroSpace_mono A (by decide)) (acWordZeroSpace_mono A (by decide)) small
    (mat A) causal c (mat_acWordZeroSpace ho 4 (by omega)) (diag_acWordZeroSpace A 4)
    (mat_acWordZeroSpace ho 5 (by omega)) (diag_acWordZeroSpace A 5)
    f C clock (fun j => acWordZeroSpace_mono A (by have := j.isLt; omega)
      (paid (j.val+1) (by have := j.isLt; omega))) (paid 5 (by omega))
    units hp

/-- The original two-grade payment is one case of the shared minor. -/
theorem forward_word_six_greedy_minor_of_dim_cap {s p : ℕ}
    {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1) → K}
    (ha : Matrix.IsLowerTriangular A) (ho : HasACWordOrder p A b) (hp : 6 ≤ p)
    (small : finrank K (acWordZeroSpace A 6) ≤ finrank K (acWordZeroSpace A 4) + 3) :
    let U := acWordZeroSpace A 6
    let P (j : Fin 6) := normalize U (nodes A ^ (j.val+1))
    ∀ C : WeakRowCompression (d:=5) P ((normalize U).comp (mat A)),
      let i := C.label 0
      (Matrix.of fun j : Fin 4 =>
        ![P j.succ.castSucc i-nodes A i*P j.castSucc.castSucc i,
          P j.succ.castSucc i/((j.val+2 : ℕ) : K),
          P j.succ.succ i/((j.val+3 : ℕ) : K),
          P j.succ.succ i/(((j.val+2)*(j.val+3) : ℕ) : K)]).det = 0 :=
  forward_word_six_greedy_minor_of_dim_caps ha ho hp (Or.inl small)

end RKResearch.Certified.Graded.Chronological
