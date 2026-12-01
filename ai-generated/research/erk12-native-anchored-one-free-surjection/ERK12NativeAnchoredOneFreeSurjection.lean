module
public import ERKNativeAnchoredFixedProfilePole
public import ERK12NativeAnchoredScalarAdvance
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Prod

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12
open Polynomial Module
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- A genuine one-free opening sends a three-dimensional
input (affine head plus free axis) into the three-dimensional
quadratic output. This is equality by the injectivity of the
anchored primitive on the original five model coordinates.
In particular the literal weight itself has a paid preimage. -/
theorem anchored_one_free_opening_pays_weight_preimage
    (M : Finset K) (five : M.card=5) (x0 : ∀ x ∈ M,x ≠ 0)
    {γ : K} (γM : γ ∈ M) (z : K→K) (nz : ∀ x ∈ M,z x ≠ 0)
    (forward : ∀ f P : K[X],f.natDegree ≤ 5 → f.eval 0=0 → P.natDegree ≤ 1 →
      (∀ x ∈ M,x ≠ γ → f.eval x=z x*P.eval x) →
      ∃ Q : K[X],Q.natDegree ≤ 2 ∧ ∀ x ∈ M,(primitive f).eval x=z x*Q.eval x) :
    ∃ f P : K[X],f.natDegree ≤ 5 ∧ f.eval 0=0 ∧ P.natDegree ≤ 1 ∧
      (∀ x ∈ M,(primitive f).eval x=z x) ∧
      ∀ x ∈ M,x ≠ γ → f.eval x=z x*P.eval x := by
  let N := degreeLT K 2
  let Q := degreeLT K 3
  let Z (x : K) : K := if x=γ then 0 else z x
  let D (x : K) : K := if x=γ then 1 else 0
  let ψ := anchoredGridInput M D 1
  let Prep : (N × K) →ₗ[K] K[X] := ((anchoredGridInput M Z).comp N.subtype).coprod
    ((LinearMap.id : K →ₗ[K] K).smulRight ψ)
  let I : (N × K) →ₗ[K] (M→K) := ((weightedGridValues M (fun _=>1)).comp primitive).comp Prep
  let O : Q →ₗ[K] (M→K) := (weightedGridValues M z).comp Q.subtype
  have prep (v : N × K) : Prep v=anchoredGridInput M Z (v.1:K[X])+v.2 • ψ := rfl
  have degree (v : N × K) : (Prep v).natDegree ≤ 5 := by
    rw [prep,smul_eq_C_mul]
    exact natDegree_add_le_of_degree_le (anchored_grid_input_degree M five Z _)
      ((natDegree_C_mul_le _ _).trans (anchored_grid_input_degree M five D _))
  have anchor (v : N × K) : (Prep v).eval 0=0 := by
    rw [prep,smul_eq_C_mul,eval_add,eval_mul,anchored_grid_input_zero]
    change 0+(C v.2).eval 0*(anchoredGridInput M D 1).eval 0=0
    rw [anchored_grid_input_zero,mul_zero,zero_add]
  have room (v : N × K) : (v.1:K[X]).natDegree ≤ 1 :=
    (natDegree_le_iff_mem_degreeLT_succ _ _).mpr v.1.property
  have modelEval (v : N × K) (x : K) (xm : x ∈ M) :
      (Prep v).eval x=Z x*(v.1:K[X]).eval x+v.2*D x := by
    rw [prep,smul_eq_C_mul,eval_add,eval_mul,eval_C,anchored_grid_input_val M Z _ xm (x0 x xm)]
    change _+v.2*(anchoredGridInput M D 1).eval x=_
    rw [anchored_grid_input_val M D _ xm (x0 x xm),eval_one,mul_one]
  have fits (v : N × K) (x : K) (xm : x ∈ M) (xγ : x ≠ γ) :
      (Prep v).eval x=z x*(v.1:K[X]).eval x := by
    simp only [modelEval v x xm,Z,D,if_neg xγ,mul_zero,add_zero]
  have fitGamma (v : N × K) : (Prep v).eval γ=v.2 := by
    simp only [modelEval v γ γM,Z,D,if_pos rfl,zero_mul,mul_one,zero_add]
  have included : I.range≤O.range := by
    rintro _ ⟨v,rfl⟩
    obtain ⟨P,Pd,paid⟩ := forward (Prep v) (v.1:K[X]) (degree v) (anchor v) (room v) (fits v)
    refine ⟨⟨P,(natDegree_le_iff_mem_degreeLT_succ _ _).mp Pd⟩,?_⟩
    funext i
    change z (i:K)*P.eval (i:K)=1*(primitive (Prep v)).eval (i:K)
    rw [one_mul,paid (i:K) i.property]
  have inj : Function.Injective I := by
    apply (injective_iff_map_eq_zero I).mpr
    intro v zero
    have h (x : K) (xm : x ∈ M) : (primitive (Prep v)).eval x=x^2*(0:K[X]).eval x := by
      have pv := congrFun zero (⟨x,xm⟩ : M)
      change 1*(primitive (Prep v)).eval x=0 at pv
      simpa only [eval_zero,mul_zero,one_mul] using pv
    have pe : Prep v=0 := by
      rw [paid_anchored_primitive_inverse_is_derivative M five x0 (degree v) (anchor v)
        (U:=0) (by simp) h,mul_zero,derivative_zero]
    have z2 : v.2=0 := by
      rw [←fitGamma v,pe,eval_zero]
    have z1 : (v.1:K[X])=0 := by
      let S := M.erase γ
      have card : S.card=4 := by dsimp only [S]; rw [Finset.card_erase_of_mem γM,five]
      apply equal_poly_of_natDegree_lt_finite_grid S ((room v).trans_lt (by rw [card]; decide))
        (by rw [card,natDegree_zero]; decide)
      intro x sx
      obtain ⟨xγ,xm⟩ := Finset.mem_erase.mp sx
      have h := fits v x xm xγ
      rw [pe,eval_zero] at h
      rw [eval_zero]
      exact (mul_eq_zero.mp h.symm).resolve_left (nz x xm)
    exact Prod.ext (Subtype.ext z1) z2
  let E := degreeLTEquiv K 2
  let F := degreeLTEquiv K 3
  letI : Module.Finite K N := Module.Finite.of_injective E.toLinearMap E.injective
  letI : Module.Finite K Q := Module.Finite.of_injective F.toLinearMap F.injective
  have nin : finrank K (N × K)=3 := by
    have nf : finrank K N=2 := E.finrank_eq.trans (Module.finrank_fin_fun K)
    rw [Module.finrank_prod,nf,Module.finrank_self]
  have nout : finrank K Q=3 := F.finrank_eq.trans (Module.finrank_fin_fun K)
  have eq : I.range=O.range := Submodule.eq_of_le_of_finrank_le included
    ((LinearMap.finrank_range_le O).trans_eq (nout.trans nin.symm) |>.trans_eq
      (LinearMap.finrank_range_of_inj inj).symm)
  let oneQ : Q := ⟨1,(natDegree_le_iff_mem_degreeLT_succ _ _).mp (by simp)⟩
  have target : O oneQ ∈ O.range := ⟨oneQ,rfl⟩
  rw [←eq] at target
  obtain ⟨v,pv⟩ := target
  refine ⟨Prep v,(v.1:K[X]),degree v,anchor v,room v,?_,fits v⟩
  intro x xm
  have p := congrFun pv (⟨x,xm⟩ : M)
  change 1*(primitive (Prep v)).eval x=z x*(1:K[X]).eval x at p
  simpa only [one_mul,eval_one,mul_one] using p

#print axioms anchored_one_free_opening_pays_weight_preimage
end
end RKResearch.Certified.Graded.ERK12
end
