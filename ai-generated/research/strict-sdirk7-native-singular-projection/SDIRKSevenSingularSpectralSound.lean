module
public import SDIRKSevenSingularSpectralProgram
public import SDIRKSevenSingularLinearSound
public import SDIRKSevenSingularFixedActual
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open RKResearch RKResearch.Certified.Graded.SDIRKSeven.Border

noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [CharZero K]
local instance : Arithmetic K := ringArith K
local instance : Arithmetic Int := coeffIntArith
local instance : Arithmetic GhostV := ghostVArith
local instance (A : Type*) [Arithmetic A] : Arithmetic (List A) := listArith A

abbrev singularZRead (u z : K) (hu : arithmeticKappa u=0) (a : List (List Int)) : K :=
  (coeffListMap (ghostVRead u hu) z).f (singularZLoad a)

theorem singularZZero_read {z u : K} (hu : arithmeticKappa u=0) (a : SingularZ)
    (e : a.all ghostVZero=true) : (coeffListMap (ghostVRead u hu) z).f a=0 :=
  coeffEval_of_zero _ _ a _ e (ghostVRead_zero u hu)

theorem singularVZero_read {z u v : K} (hu : arithmeticKappa u=0) (a : SingularV)
    (e : a.all (·.all ghostVZero)=true) :
    (coeffListMap (coeffListMap (ghostVRead u hu) z) v).f a=0 :=
  coeffEval_of_zero _ _ a _ e (fun x e=>singularZZero_read hu x e)

/-- An integer cofactor identity projects the literal crossing read without
assuming a coefficient or a resultant retains its generic degree. -/
theorem singular_projection_product_zero {front : Bool} {t : SingularProjectionCertificate}
    (h : singularProjectionPassed front t=true) (n : t.norm≠0)
    {z u v : K} (hu : arithmeticKappa u=0) (hz : z≠0)
    (hq : causalQ z (causalPhaseCoeffs u front) (arithmeticCoeffs v)=0)
    (hp : causalP z (causalPhaseCoeffs u front) (arithmeticCoeffs v)=0) :
    (singularZRead u z hu t.stride2)*(singularZRead u z hu t.stride1)^2*
      (singularZRead u z hu t.stride0)^3*(singularZRead u z hu t.degree30)=0 := by
  let f := ghostVRead u hu
  let d := coeffListMap f z
  let g := coeffListMap d v
  let zz : SingularV := [[numR 0,numR 1]]
  let uu : SingularV := [[ghostVRoot]]
  let vv : SingularV := [[],[numR 1]]
  have rz : g.f zz=z := (ghostListRead_const d v _).trans (ghostListRead_root f z)
  have ru : g.f uu=u := (ghostListRead_const d v _).trans
    ((ghostListRead_const f z _).trans (ghostVRead_root u hu))
  have rv : g.f vv=v := by
    have one : d.f [numR 1]=1 := by
      change coeffEval f.f z [numR 1]=1
      simp [coeffEval,ProgramMap.num,native_num]
    change d.f []+v*(d.f [numR 1]+v*0)=v
    rw [show d.f []=0 from rfl,one]
    ring
  let H := if front then ghostBank false uu else simpleZBank
  let B := ghostBank false vv
  let hh := causalPhaseCoeffs u front
  let bb := arithmeticCoeffs v
  have hr (i : Fin 3) : g.f (H i)=2*hh i := by
    have e := simpleFrontBank_read g front uu i
    rwa [ru] at e
  have br (i : Fin 3) : g.f (B i)=2*bb i := by
    have e := ghostBank_read g false vv i
    simpa only [rv,ghostBankGap,ghostBankScale,Bool.false_eq_true,↓reduceIte] using e
  have q : g.f (singularLinearTapes front).1=0 := by
    change g.f (ghostPairTapeQ zz H B)=0
    rw [ghostPairTapeQ_read g zz H B 2 2 hh bb hr br,rz,hq,mul_zero]
  have p : g.f (singularLinearTapes front).2=0 := by
    change g.f (ghostPairTapeP zz H B)=0
    rw [ghostPairTapeP_read g zz H B 2 2 hh bb hr br,rz,hp,mul_zero]
  have result := singularVZero_read (z:=z) (v:=v) hu (singularProjectionDifference front t) h
  change g.f (singularProjectionDiff zz (singularLinearTapes front).1 (singularLinearTapes front).2
    [singularZLoad t.degree30] [singularZLoad t.stride2] [singularZLoad t.stride1] [singularZLoad t.stride0]
    (t.qWeight.map singularZLoad) (t.pWeight.map singularZLoad) t.norm)=0 at result
  have cRead (x : SingularZ) : g.f [x]=d.f x := ghostListRead_const d v x
  simp only [singularProjectionDiff,subR,ProgramMap.add,ProgramMap.mul,ProgramMap.neg,ProgramMap.int,
    ProgramMap.power,native_pow,rz,q,p,mul_zero,zero_add,neg_eq_zero,cRead] at result
  have nZ : (t.norm:K)*z^24≠0 := mul_ne_zero (Int.cast_ne_zero.mpr n) (pow_ne_zero _ hz)
  have e : ((t.norm:K)*z^24)*((singularZRead u z hu t.stride2)*(singularZRead u z hu t.stride1)^2*
      (singularZRead u z hu t.stride0)^3*(singularZRead u z hu t.degree30))=0 := by
    change ((t.norm:K)*z^24)* (d.f (singularZLoad t.stride2)*(d.f (singularZLoad t.stride1))^2*
      (d.f (singularZLoad t.stride0))^3*d.f (singularZLoad t.degree30))=0
    simpa only [mul_assoc] using result
  exact (mul_eq_zero.mp e).resolve_left nZ

theorem singular_reduced_gap_zero {front : Bool} {t : SingularGapCertificate}
    (h : singularGapScalePassed front t=true) (tail : singularLinearTailCheck front=true)
    {z u v : K} (hu : arithmeticKappa u=0) (hz : z≠0)
    (hq : causalQ z (causalPhaseCoeffs u front) (arithmeticCoeffs v)=0)
    (hp : causalP z (causalPhaseCoeffs u front) (arithmeticCoeffs v)=0) :
    singularZRead u z hu t.const+v*singularZRead u z hu t.lead=0 := by
  let f := ghostVRead u hu
  let d := coeffListMap f z
  let zz : SingularZ := [numR 0,numR 1]
  have rz : d.f zz=z := ghostListRead_root f z
  simp only [singularGapScalePassed,Bool.and_eq_true] at h
  have c := singularZZero_read (z:=z) hu _ h.1
  have l := singularZZero_read (z:=z) hu _ h.2
  change d.f (singularGapDiff zz (singularLinearConst front) (singularZLoad t.const))=0 at c
  change d.f (singularGapDiff zz (singularLinearLead front) (singularZLoad t.lead))=0 at l
  simp only [singularGapDiff,subR,ProgramMap.add,ProgramMap.mul,ProgramMap.neg,ProgramMap.power,
    native_pow,rz,←sub_eq_add_neg,sub_eq_zero] at c l
  have e := singularLinearContact_of_tail_check tail hu hq hp
  change d.f (singularLinearConst front)+v*d.f (singularLinearLead front)=0 at e
  rw [c,l] at e
  have w : z^14*(d.f (singularZLoad t.const)+v*d.f (singularZLoad t.lead))=0 := by
    rw [←e]
    ring
  exact (mul_eq_zero.mp w).resolve_left (pow_ne_zero _ hz)

theorem singular_quartic_gap {z u v : K} (hu : arithmeticKappa u=0)
    {f : List (List Int)} {t : SingularGapCertificate} {g : SingularQuarticRead} {stride : Nat}
    (hn : g.readScale≠0) (hm : g.unitNorm≠0) (c : singularQuarticPassed f t g stride=true)
    (hf : singularZRead u z hu f=0)
    (read : singularZRead u z hu t.const+v*singularZRead u z hu t.lead=0) : v=stride := by
  let d := coeffListMap (ghostVRead u hu) z
  let F := singularZLoad f
  let a := singularZLoad t.const
  let b := singularZLoad t.lead
  simp only [singularQuarticPassed,Bool.and_eq_true] at c
  have h₁ := singularZZero_read (z:=z) hu _ c.1
  have h₂ := singularZZero_read (z:=z) hu _ c.2
  change d.f (singularQuarticReadDiff F a b (singularZLoad g.readQuot) stride g.readScale)=0 at h₁
  change d.f (singularQuarticUnitDiff F b (singularZLoad g.unitFactorWeight) (singularZLoad g.unitLeadWeight) g.unitNorm)=0 at h₂
  change d.f F=0 at hf
  change d.f a+v*d.f b=0 at read
  simp only [singularQuarticReadDiff,subR,ProgramMap.add,ProgramMap.mul,ProgramMap.neg,ProgramMap.num,
    ProgramMap.int,native_num,hf,zero_mul,neg_zero,add_zero] at h₁
  simp only [singularQuarticUnitDiff,subR,ProgramMap.add,ProgramMap.mul,ProgramMap.neg,ProgramMap.int,
    hf,mul_zero,zero_add,←sub_eq_add_neg,sub_eq_zero] at h₂
  have nb : d.f b≠0 := fun e=> (Int.cast_ne_zero.mpr hm) (by rw [e,mul_zero] at h₂; exact h₂.symm)
  have rr := (mul_eq_zero.mp h₁).resolve_left (Int.cast_ne_zero.mpr hn)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp (show (v-(stride:K))*d.f b=0 from by
    rw [sub_mul]; linear_combination read-rr)).resolve_right nb))

theorem singular_degree30_zero
    {front : Bool} {t : SingularProjectionCertificate} {g : SingularGapCertificate}
    (proj : singularProjectionPassed front t=true) (hN : t.norm≠0)
    (scales : singularGapScalePassed front g=true) (tail : singularLinearTailCheck front=true)
    (g₂ : singularQuarticPassed t.stride2 g (g.reads 0) 2=true)
    (g₁ : singularQuarticPassed t.stride1 g (g.reads 1) 1=true)
    (g₀ : singularQuarticPassed t.stride0 g (g.reads 2) 0=true)
    (s : ∀ i,(g.reads i).readScale≠0 ∧ (g.reads i).unitNorm≠0)
    {z u v : K} (hu : arithmeticKappa u=0) (hz : z≠0) (v2 : v≠2) (v1 : v≠1) (v0 : v≠0)
    (hq : causalQ z (causalPhaseCoeffs u front) (arithmeticCoeffs v)=0)
    (hp : causalP z (causalPhaseCoeffs u front) (arithmeticCoeffs v)=0) : singularZRead u z hu t.degree30=0 := by
  have p := singular_projection_product_zero proj hN hu hz hq hp
  have r := singular_reduced_gap_zero scales tail hu hz hq hp
  have a : singularZRead u z hu t.stride2≠0 := fun e=>v2 (by
    simpa using singular_quartic_gap hu (s 0).1 (s 0).2 g₂ e r)
  have b : singularZRead u z hu t.stride1≠0 := fun e=>v1 (by
    simpa using singular_quartic_gap hu (s 1).1 (s 1).2 g₁ e r)
  have c : singularZRead u z hu t.stride0≠0 := fun e=>v0 (by
    simpa using singular_quartic_gap hu (s 2).1 (s 2).2 g₀ e r)
  exact (mul_eq_zero.mp p).resolve_left (mul_ne_zero (mul_ne_zero a (pow_ne_zero _ b)) (pow_ne_zero _ c))

#print axioms singular_projection_product_zero
#print axioms singular_reduced_gap_zero
#print axioms singular_degree30_zero
end
end RKResearch.Certified.MixedResidue.AAFour
end
