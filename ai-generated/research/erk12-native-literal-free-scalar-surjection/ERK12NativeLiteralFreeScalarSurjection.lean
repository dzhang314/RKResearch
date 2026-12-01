module
public import ERK12NativeLiteralFreeScalarGrid
public import ERKNativeAnchoredFixedProfilePole

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12
open Polynomial Module
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- A paid fixed-grid map from an ordinary polynomial flag plus
the exact independently free axes is onto a room of the same
dimension. Only incoming support/separation is needed; the
argument uses the injective genuine primitive, not an inverse
method or reverse order. -/
theorem literal_anchored_free_flag_interface_surjective
    (M F G : Finset K) (five : M.card=5) (x0 : ∀ x∈M,x≠0) (sub : F⊆M)
    (z v : K→K) (s t : ℕ) (room : s<(M \ F).card)
    (support : ∀ x∈M,x∉F→z x≠0)
    (balance : (s+1)+F.card=(t+1)+G.card)
    (forward : ∀ f P : K[X],f.natDegree≤5 → f.eval 0=0 → P.natDegree≤s →
      (∀ x∈M,x∉F → f.eval x=z x*P.eval x) →
        ∃ T : K[X],T.natDegree≤t ∧
          ∀ x∈M,x∉G → (primitive f).eval x=v x*T.eval x)
    (P : K[X]) (Pd : P.natDegree≤t) (read : G→K) :
    ∃ f T : K[X],f.natDegree≤5 ∧ f.eval 0=0 ∧ T.natDegree≤s ∧
      (∀ x∈M,(primitive f).eval x=(if hx : x∈G then read ⟨x,hx⟩ else v x*P.eval x)) ∧
      ∀ x∈M,x∉F → f.eval x=z x*T.eval x := by
  let I := degreeLT K (s+1)
  let O := degreeLT K (t+1)
  let prep : (I × (F→K)) →ₗ[K] K[X] := (literalAnchoredReadInterpolation M five x0).comp
    (literalFreeModelFlagRead M F z s)
  let pay : (I × (F→K)) →ₗ[K] (M→K) :=
    ((weightedGridValues M fun _=>1).comp primitive).comp prep
  let out : (O × (G→K)) →ₗ[K] (M→K) := literalFreeModelFlagRead M G v t
  have degree (p : I × (F→K)) : (prep p).natDegree≤5 :=
    literal_anchored_read_interpolation_degree M five x0 _
  have anchor (p : I × (F→K)) : (prep p).eval 0=0 :=
    literal_anchored_read_interpolation_zero M five x0 _
  have old (p : I × (F→K)) : (p.1:K[X]).natDegree≤s :=
    (natDegree_le_iff_mem_degreeLT_succ _ _).mpr p.1.property
  have input (p : I × (F→K)) (x : K) (xm : x∈M) :
      (prep p).eval x=(if hx : x∈F then p.2 ⟨x,hx⟩ else z x*(p.1:K[X]).eval x) := by
    change (literalAnchoredReadInterpolation M five x0 (literalFreeModelFlagRead M F z s p)).eval x=_
    rw [literal_anchored_read_interpolation_eval M five x0 _ xm]
    exact literal_free_model_flag_read_at M F z s p ⟨x,xm⟩
  have off (p : I × (F→K)) (x : K) (xm : x∈M) (xf : x∉F) :
      (prep p).eval x=z x*(p.1:K[X]).eval x := by rw [input p x xm,dite_eq_right xf]
  have incl : pay.range≤out.range := by
    rintro _ ⟨p,rfl⟩
    obtain ⟨Q,Qd,obs⟩ := forward (prep p) (p.1:K[X]) (degree p) (anchor p) (old p) (off p)
    let q : O × (G→K) := (⟨Q,(natDegree_le_iff_mem_degreeLT_succ _ _).mp Qd⟩,
      fun x : G=>(primitive (prep p)).eval (x:K))
    refine ⟨q,?_⟩
    funext x
    change literalFreeModelFlagRead M G v t q x=1*(primitive (prep p)).eval (x:K)
    rw [literal_free_model_flag_read_at M G v t q x,one_mul]
    by_cases h : (x:K)∈G
    · rw [dite_eq_left h]
    · rw [dite_eq_right h]
      exact (obs (x:K) x.property h).symm
  have inj : Function.Injective pay := by
    apply (injective_iff_map_eq_zero pay).mpr
    intro p zero
    have van (x : K) (xm : x∈M) : (primitive (prep p)).eval x=x^2*(0:K[X]).eval x := by
      have e := congrFun zero (⟨x,xm⟩ : M)
      change (1:K)*(primitive (prep p)).eval x=0 at e
      simpa only [one_mul,eval_zero,mul_zero] using e
    have prep0 : prep p=0 := by
      rw [paid_anchored_primitive_inverse_is_derivative M five x0 (degree p) (anchor p)
        (U:=0) (by simp) van,mul_zero,derivative_zero]
    have free0 : p.2=0 := by
      funext x
      have e := input p (x:K) (sub x.property)
      rw [dite_eq_left x.property,prep0,eval_zero] at e
      exact e.symm
    have reg0 : (p.1:K[X])=0 := by
      apply equal_poly_of_natDegree_lt_finite_grid (M \ F) ((old p).trans_lt room)
        (by rw [natDegree_zero]; omega)
      intro x xm
      obtain ⟨inM,outF⟩ := Finset.mem_sdiff.mp xm
      have e := off p x inM outF
      rw [prep0,eval_zero] at e
      rw [eval_zero]
      exact (mul_eq_zero.mp e.symm).resolve_left (support x inM outF)
    exact Prod.ext (Subtype.ext reg0) free0
  let E := degreeLTEquiv K (s+1)
  let D := degreeLTEquiv K (t+1)
  letI : Module.Finite K I := Module.Finite.of_injective E.toLinearMap E.injective
  letI : Module.Finite K O := Module.Finite.of_injective D.toLinearMap D.injective
  have idim : finrank K I=s+1 := E.finrank_eq.trans (Module.finrank_fin_fun K)
  have odim : finrank K O=t+1 := D.finrank_eq.trans (Module.finrank_fin_fun K)
  have fi : finrank K (F→K)=F.card :=
    (Module.finrank_fintype_fun_eq_card K).trans (Fintype.card_coe F)
  have gi : finrank K (G→K)=G.card :=
    (Module.finrank_fintype_fun_eq_card K).trans (Fintype.card_coe G)
  have dims : finrank K (I × (F→K))=finrank K (O × (G→K)) := by
    rw [Module.finrank_prod,Module.finrank_prod,idim,odim,fi,gi]
    exact balance
  have same : pay.range=out.range := Submodule.eq_of_le_of_finrank_le incl
    ((LinearMap.finrank_range_le out).trans_eq dims.symm |>.trans_eq
      (LinearMap.finrank_range_of_inj inj).symm)
  let target : O × (G→K) := (⟨P,(natDegree_le_iff_mem_degreeLT_succ _ _).mp Pd⟩,read)
  have m : out target∈out.range := ⟨target,rfl⟩
  rw [←same] at m
  obtain ⟨p,pp⟩ := m
  refine ⟨prep p,(p.1:K[X]),degree p,anchor p,old p,fun x xm=>?_,off p⟩
  have e := congrFun pp (⟨x,xm⟩ : M)
  change (1:K)*(primitive (prep p)).eval x=literalFreeModelFlagRead M G v t target ⟨x,xm⟩ at e
  rw [one_mul,literal_free_model_flag_read_at] at e
  exact e

#print axioms literal_anchored_free_flag_interface_surjective
end
end RKResearch.Certified.Graded.ERK12
end
