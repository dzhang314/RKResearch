module
public import ERK12WidthEighteenMinimumLiteralRawEightCut11AllInteriorMass
public import ERK12WidthEighteenMinimumLiteralRawEightCut11ClippedMoments
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial CardinalPair
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b v : Fin 18→K}

/-- The anchor-preserving cardinal vanishes at every different
original off-unit score, including numeric zero. -/
theorem actual_raw_eight_cardinal_other_offunit
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b)
    {g x : K} (hg : originalLobattoClockD g=0) (hx : x∈originalOffUnitSignedScores A b)
    (different : x≠g) :
    (cardinalInput g).eval x=0 := by
  rcases ((actual_minimum_literal_axis_entire_raw_exact_grid strict ho f6 last axis raw).2 x).mp hx
    with h0|root
  · rw [h0]
    exact cardinal_input_anchored g
  · exact cardinal_input_other_zero g x different hg root

theorem actual_raw_eight_cardinal_diag_value_ne_zero
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b)
    {g : K} (hg : originalLobattoClockD g=0) :
    (cardinalInput g).eval g≠0 := by
  classical
  let S := originalOffUnitSignedScores A b
  have six : S.card=6 := (actual_minimum_literal_axis_entire_raw_exact_grid strict ho f6 last axis raw).1
  intro z
  have nz : cardinalInput g≠0 := by
    intro no
    exact cardinal_input_primitive_nonzero g g hg hg (by rw [no,map_zero,eval_zero])
  apply nz
  apply eq_zero_of_degree_lt_of_eval_finset_eq_zero S
  · rw [degree_eq_natDegree nz,six]
    exact_mod_cast (cardinal_input_degree g).trans_lt (by decide : 5<6)
  · intro x hx
    by_cases same : x=g
    · simpa only [same] using z
    · exact actual_raw_eight_cardinal_other_offunit strict ho f6 last axis raw hg hx same

/-- A cardinal's complete allowed read is the one literal
interior-pool mass times the appropriate reflected-clock power. -/
theorem actual_raw_eight_cardinal_offunit_moment
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b)
    {g : K} (hg : originalLobattoClockD g=0) (k : ℕ) :
    rawEightOffUnitMoment A b v k (cardinalInput g)=
      originalAllowedBlockMass A b g v*(1-g)^k*(cardinalInput g).eval g := by
  classical
  have gS : g∈originalOffUnitSignedScores A b :=
    ((actual_minimum_literal_axis_entire_raw_exact_grid strict ho f6 last axis raw).2 g).mpr (Or.inr hg)
  rw [raw_eight_offunit_moment_apply,Finset.sum_eq_single_of_mem g gS]
  intro x hx ne
  rw [actual_raw_eight_cardinal_other_offunit strict ho f6 last axis raw hg hx ne,mul_zero]

omit [CharZero K] in
private theorem raw_eight_three_power_matrix_det (y : Fin 3→K) :
    (Matrix.of (fun i j : Fin 3=>(y j)^i.val)).det=
      (y 1-y 0)*(y 2-y 0)*(y 2-y 1) := by
  rw [Matrix.det_fin_three]
  norm_num [Matrix.of_apply]; ring

omit [CharZero K] in
private theorem raw_eight_three_power_interpolation (y : Fin 3→K)
    (sep : Function.Injective y) (j : Fin 3) :
    ∃ a : Fin 3→K,∀ k : Fin 3,(∑ l : Fin 3,(y l)^k.val*a l)=if k=j then 1 else 0 := by
  let M := Matrix.of (fun k l : Fin 3=>(y l)^k.val)
  have dyd (q l : Fin 3) (ne : q≠l) : y q-y l≠0 :=
    sub_ne_zero.mpr (fun e=>ne (sep e))
  have det : M.det≠0 := by
    change (Matrix.of (fun k l : Fin 3=>(y l)^k.val)).det≠0
    rw [raw_eight_three_power_matrix_det]
    exact mul_ne_zero (mul_ne_zero (dyd 1 0 (by decide)) (dyd 2 0 (by decide)))
      (dyd 2 1 (by decide))
  have onto : Function.Surjective M.mulVec :=
    (Matrix.mulVec_surjective_iff_isUnit (A:=M)).mpr
      ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr det))
  let rhs (k : Fin 3) : K := if k=j then 1 else 0
  obtain ⟨w,read⟩ := onto rhs
  refine ⟨w,fun k=>?_⟩
  exact congrFun read k

private theorem raw_eight_moment_basis_assemble
    (y : Fin 3→K) (sep : Function.Injective y)
    (M : Fin 3 → K[X] →ₗ[K] K) (Q : Fin 3→K[X])
    (qD : ∀ j,(Q j).natDegree≤5) (qM : ∀ k j : Fin 3,M k (Q j)=(y j)^k.val) :
    ∃ B : Fin 3→K[X],(∀ j,(B j).natDegree≤5) ∧
      ∀ k j : Fin 3,M k (B j)=if k=j then 1 else 0 := by
  choose a reads using raw_eight_three_power_interpolation y sep
  let B (j : Fin 3) : K[X] := ∑ l : Fin 3,a j l • Q l
  refine ⟨B,?_,?_⟩
  · intro j
    unfold B
    exact natDegree_sum_le_of_forall_le Finset.univ (fun l=>a j l • Q l)
      (fun l _=>(natDegree_smul_le (a j l) (Q l)).trans (qD l))
  · intro k j
    change M k (∑ l : Fin 3,a j l • Q l)=_
    rw [map_sum]
    have one (l : Fin 3) : M k (a j l • Q l)=(y l)^k.val*a j l := by
      have h := map_smul (M k) (a j l) (Q l)
      simpa only [qM,smul_eq_mul,mul_comm] using h
    simpa only [one] using reads j k

private theorem raw_eight_moment_normalize
    (M : K[X] →ₗ[K] K) (P : K[X]) (u a s : K)
    (read : M P=u*s*a) (nz : u*a≠0) :
    M ((u*a)⁻¹ • P)=s := by
  calc
    _=(u*a)⁻¹*(u*s*a) := by rw [map_smul,smul_eq_mul,read]
    _=((u*a)⁻¹*(u*a))*s := by ring
    _=_ := by rw [inv_mul_cancel₀ nz,one_mul]

private theorem raw_eight_weighted_moment_interpolation
    (y μ w : Fin 3→K) (P : Fin 3→K[X]) (M : Fin 3 → K[X] →ₗ[K] K)
    (sep : Function.Injective y) (nz : ∀ j,μ j*w j≠0) (dP : ∀ j,(P j).natDegree≤5)
    (read : ∀ k j : Fin 3,M k (P j)=μ j*(y j)^k.val*w j) :
    ∃ B : Fin 3→K[X],(∀ j,(B j).natDegree≤5) ∧
      ∀ k j : Fin 3,M k (B j)=if k=j then 1 else 0 := by
  let Q (j : Fin 3) : K[X] := (μ j*w j)⁻¹ • P j
  have qM (k j : Fin 3) : M k (Q j)=(y j)^k.val :=
    raw_eight_moment_normalize (M k) (P j) (μ j) (w j) ((y j)^k.val) (read k j) (nz j)
  have qD (j : Fin 3) : (Q j).natDegree≤5 :=
    (natDegree_smul_le ((μ j*w j)⁻¹) (P j)).trans (dP j)
  exact raw_eight_moment_basis_assemble y sep M Q qD qM

/-- Three different actual interior clocks with nonzero actual
ray mass give a genuine degree-five basis for the three quotient
moments. The basis is not asserted to be a physical stage set. -/
theorem actual_raw_eight_offunit_moment_basis
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b) (eight : ((physicalZeroSites b).erase 0).card=8)
    (vThree : v∈primitiveBack A b 3) (outside : v∉minimumLiteralAllowedDual A b)
    (x : Fin 3→K) (separate : Function.Injective x)
    (nonzero : ∀ j,x j≠0) (roots : ∀ j,originalLobattoClockD (x j)=0) :
    ∃ B : Fin 3→K[X],(∀ j,(B j).natDegree≤5) ∧
      ∀ k j : Fin 3,rawEightOffUnitMoment A b v k.val (B j)=if k=j then 1 else 0 := by
  classical
  apply raw_eight_weighted_moment_interpolation (K:=K)
    (fun j=>1-x j) (fun j=>originalAllowedBlockMass A b (x j) v)
    (fun j=>(cardinalInput (x j)).eval (x j)) (fun j=>cardinalInput (x j))
    (fun k=>rawEightOffUnitMoment A b v k.val)
  · intro i j e
    apply separate
    have dd := congrArg (fun r : K=>1-r) e
    simpa only [sub_sub_cancel] using dd
  · intro j
    exact mul_ne_zero
      (actual_minimum_literal_raw_eight_cut11_nonzero_interior_mass (A:=A) (b:=b) (v:=v) (g:=x j)
        strict ho f6 last axis raw eight vThree outside (nonzero j) (roots j))
      (actual_raw_eight_cardinal_diag_value_ne_zero (A:=A) (b:=b) (g:=x j)
        strict ho f6 last axis raw (roots j))
  · intro j
    exact cardinal_input_degree (x j)
  · intro k j
    exact actual_raw_eight_cardinal_offunit_moment (A:=A) (b:=b) (v:=v) (g:=x j)
      strict ho f6 last axis raw (roots j) k.val

#print axioms actual_raw_eight_cardinal_diag_value_ne_zero
#print axioms actual_raw_eight_offunit_moment_basis

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
