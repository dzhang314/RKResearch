module
public import ERK12NativeCardinalDegree
public import ERK12NativeMissingModelDoubleFactor
public import ERK12NativeAnchoredGridPrimitive
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12
open Polynomial CardinalPair
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

theorem original_fixed_root_nonzero {x : K} (h : originalLobattoClockD x=0) : x ≠ 0 := by
  intro zero
  rw [zero] at h
  norm_num [originalLobattoClockD] at h

private theorem two_literal_cardinal_input_combination_nonzero
    {γ δ a b : K} (different : γ ≠ δ) (a0 : a ≠ 0) :
    a • cardinalInput γ + b • cardinalInput δ ≠ 0 := by
  intro equal
  have top := congrArg (fun f : K[X]=>f.coeff 5) equal
  have next := congrArg (fun f : K[X]=>f.coeff 4) equal
  have t : a*(132:K)^4+b*132^4=0 := by
    simpa [Polynomial.coeff_smul,cardinalInput,coeff_add,coeff_monomial,smul_eq_mul] using top
  have n : a*(132^3*cardinalQ3 (132*γ))+b*(132^3*cardinalQ3 (132*δ))=0 := by
    simpa [Polynomial.coeff_smul,cardinalInput,coeff_add,coeff_monomial,smul_eq_mul] using next
  have scalar : (132:K)^4 ≠ 0 := by norm_num
  have sum : a+b=0 := (mul_eq_zero.mp
    (show (a+b)*(132:K)^4=0 by linear_combination t)).resolve_right scalar
  simp only [cardinalQ3] at n
  have impossible : a*132^4*(γ-δ)=0 := by
    linear_combination n-((132:K)^3*(132*δ-330))*sum
  exact mul_ne_zero (mul_ne_zero a0 scalar) (sub_ne_zero.mpr different) impossible

/-- Two actually distinct free anchored model cardinals cannot
have a nontrivial primitive combination vanishing on any four
true model labels. This includes sets containing one or both
of the free cardinals' own labels. -/
theorem two_literal_cardinal_primitive_columns_independent_on_four
    (R : Finset K) (four : R.card=4)
    (roots : ∀ x ∈ R,originalLobattoClockD x=0)
    {γ δ a b : K} (γr : originalLobattoClockD γ=0) (δr : originalLobattoClockD δ=0)
    (different : γ ≠ δ) (a0 : a ≠ 0)
    (van : ∀ x ∈ R,a*(primitive (cardinalInput γ)).eval x+
      b*(primitive (cardinalInput δ)).eval x=0) : False := by
  let f := a • cardinalInput γ + b • cardinalInput δ
  have deg : f.natDegree ≤ 5 := natDegree_add_le_of_degree_le
    ((natDegree_smul_le _ _).trans (cardinal_input_degree γ))
    ((natDegree_smul_le _ _).trans (cardinal_input_degree δ))
  have anchor : f.eval 0=0 := by
    simp [f,eval_add,eval_smul,cardinal_input_anchored]
  have vanish (x : K) (hx : x ∈ R) : (primitive f).eval x=0 := by
    have e := van x hx
    simpa only [f,map_add,map_smul,eval_add,eval_smul,smul_eq_mul] using e
  have someFresh : ∃ x ∈ R,x ≠ γ ∧ x ≠ δ := by
    by_contra none
    have inc : R⊆({γ,δ}:Finset K) := by
      intro x hx
      by_cases e : x=γ
      · simp [e]
      · by_cases n : x=δ
        · simp [n]
        · exact (none ⟨x,hx,e,n⟩).elim
    have count := Finset.card_le_card inc
    rw [four,Finset.card_insert_of_notMem (by simpa using different),Finset.card_singleton] at count
    omega
  obtain ⟨x,xR,xγ,xδ⟩ := someFresh
  obtain ⟨U,ud,lift⟩ := reviewed_anchored_quintic_primitive_double_factor f deg anchor
  have value : (((X:K[X])^2)*U).eval x=0 := by rw [←lift]; exact vanish x xR
  have df : (((X:K[X])^2*U).derivative).eval x=0 := by
    rw [←lift,derivative_of_reviewed_primitive]
    simp [f,eval_add,eval_smul,cardinal_input_other_zero γ x xγ γr (roots x xR),
      cardinal_input_other_zero δ x xδ δr (roots x xR)]
  obtain ⟨V,vd,sq⟩ := double_anchor_missing_model_extract
    (original_fixed_root_nonzero (roots x xR)) U ud value df
  have three : (R.erase x).card=3 := by rw [Finset.card_erase_of_mem xR,four]
  have vz : V=0 := by
    apply equal_poly_of_natDegree_lt_finite_grid (R.erase x) (by omega)
      (by rw [natDegree_zero,three]; decide)
    intro y hy
    have yr := Finset.mem_of_mem_erase hy
    have z := vanish y yr
    rw [lift,sq,eval_mul,eval_mul,eval_pow,eval_pow,eval_X,eval_sub,eval_X,eval_C] at z
    have u0 := (mul_eq_zero.mp z).resolve_left (pow_ne_zero 2 (original_fixed_root_nonzero (roots y yr)))
    have v0 := (mul_eq_zero.mp u0).resolve_left (pow_ne_zero 2 (sub_ne_zero.mpr (Finset.ne_of_mem_erase hy)))
    rw [eval_zero]
    exact v0
  have bad : primitive f=0 := by rw [lift,sq,vz,mul_zero,mul_zero]
  have equal : f=0 := by
    rw [←derivative_of_reviewed_primitive f,bad,derivative_zero]
  exact two_literal_cardinal_input_combination_nonzero different a0 equal

#print axioms two_literal_cardinal_primitive_columns_independent_on_four
end
end RKResearch.Certified.Graded.ERK12
end
