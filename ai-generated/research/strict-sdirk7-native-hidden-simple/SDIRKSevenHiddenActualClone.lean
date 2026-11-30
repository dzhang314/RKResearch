module
public import SDIRKSevenDoubleCubicPure
public import SDIRKSevenHiddenClockGeometry
public import SDIRKSevenHiddenCloneRank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch RKResearch.Certified.Graded
open scoped Matrix

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}

/-- The paid seed-clock identity transported to the genuine scaled tableau. -/
theorem actual_normalized_cubic_seed_clock (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) (i : Fin 8) :
    let B := SDIRKSix.scaleTable γ⁻¹ A
    let g := SDIRKSix.seed B
    (nodes B i-1)*g i=g 1*SDIRKSix.tapMap B 1 g i := by
  intro B g
  let z := γ⁻¹
  have h := congrFun (SDIRKSeven.cubic_seed_clock ho ha hd hγ) i
  change γ^2*(nodes A i*SDIRKSix.seed A i-γ*SDIRKSix.seed A i)=
    SDIRKSix.seed A 1*SDIRKSix.tapMap A γ (SDIRKSix.seed A) i at h
  change (nodes (SDIRKSix.scaleTable z A) i-1)*SDIRKSix.seed (SDIRKSix.scaleTable z A) i=
    SDIRKSix.seed (SDIRKSix.scaleTable z A) 1*SDIRKSix.tapMap (SDIRKSix.scaleTable z A) 1
      (SDIRKSix.seed (SDIRKSix.scaleTable z A)) i
  rw [SDIRKSix.seed_scaleTable,SDIRKSix.nodes_scaleTable,map_smul,
    SDIRKSix.tap_scaleTable z γ A (inv_mul_cancel₀ hγ)]
  simp only [Pi.smul_apply,smul_eq_mul]
  have ex : z*nodes A i-1=z*(nodes A i-γ) := by rw [mul_sub,show z*γ=1 from inv_mul_cancel₀ hγ]
  have inv2 : z^2*γ^2=1 := by rw [←mul_pow,show z*γ=1 from inv_mul_cancel₀ hγ,one_pow]
  rw [ex]
  linear_combination z^5*h-z^3*(nodes A i-γ)*SDIRKSix.seed A i*inv2

/-- The actual cubic mixed stage read survives normalization, without
requiring normalized coefficients to satisfy ordinary unscaled order. -/
theorem actual_normalized_front_D₃ (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) (z : K) (i : Fin 8) :
    let B := SDIRKSix.scaleTable z A
    let x := nodes B
    let g := SDIRKSix.seed B
    3*mat B (fun j=>(x j)^2) i-(x i)^3=x i*g i+mat B g i := by
  intro B x g
  have raw := congrFun (actual_front_D₃_mixed ho ha hd hγ) i
  change monomialStageDefect A 2 i=nodes A i*SDIRKSix.seed A i+mat A (SDIRKSix.seed A) i at raw
  rw [front_defect₃_apply] at raw
  have xeq (j : Fin 8) : x j=z*nodes A j :=
    congrFun (SDIRKSix.nodes_scaleTable z A) j
  have sq : (fun j=>(x j)^2)=z^2 • (fun j=>(nodes A j)^2) := by
    funext j
    rw [xeq]
    change (z*nodes A j)^2=z^2*(nodes A j)^2
    ring
  have gg : g=z^2 • SDIRKSix.seed A := SDIRKSix.seed_scaleTable z A
  rw [xeq,sq,gg]
  change 3*mat (SDIRKSix.scaleTable z A) (_ • _) i-_= _+mat (SDIRKSix.scaleTable z A) (_ • _) i
  simp only [SDIRKSix.mat_scaleTable,map_smul,Pi.smul_apply,smul_eq_mul]
  linear_combination z^3*raw

/-- An actual cubic-pure third row prevents the fourth from using either
first head clock. The determinant proves actual tap equality to a prior
row; no mere repeated-clock exclusion is assumed. -/
theorem actual_fourth_distinct_head_of_pure_third (ho : HasOrder 7 A b)
    (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (tp : CubicPureAt A 2) : nodes A 3≠γ ∧ nodes A 3≠nodes A 1 := by
  let z := γ⁻¹
  let B := SDIRKSix.scaleTable z A
  let x := nodes B
  let g := SDIRKSix.seed B
  let u := frontFirstGap γ A
  let a := x 3-1
  let p := B 3 0
  let q := B 3 1
  let r := B 3 2
  have near := actual_front_local_reads ho ha hd hγ
  obtain ⟨phase,kl,cub⟩ := actual_hidden_third_arithmetic ho ha hd hγ tp
  have tr : B.IsLowerTriangular := by intro i j h; change z*A i j=0; rw [@ha i j h,mul_zero]
  have dg (i) : B i i=1 := by change z*A i i=1; rw [hd,inv_mul_cancel₀ hγ]
  have x0 : x 0=1 := front_bank_clock₀ ha hd hγ
  have x1 : x 1=1+u := front_bank_clock₁ ha hd hγ
  have x2 : x 2=1+2*u := (front_bank_clock₂ hγ).trans (by rw [phase.third])
  have x3 : x 3=1+a := by dsimp [a]; ring
  have xraw (i : Fin 8) : x i=z*nodes A i := congrFun (SDIRKSix.nodes_scaleTable z A) i
  have g0 : g 0=1 := near.seed0
  have g1 : g 1=arithmeticKappa u := near.seed1
  have g2 : g 2=0 := (cubic_pure_scaled_seed_advance ho hγ 2 tp).1
  have g3 : g 3=2*(p+q*(1+u)+r*(1+2*u)+(1+a))-(1+a)^2 := by
    change 2*mat B x 3-x 3*x 3=_
    rw [front_head₃ tr dg,x0,x1,x2,x3]
    dsimp [p,q,r]
    ring
  have rowsum : p+q+r=a := by
    have e := front_head₃ tr dg (1:Fin 8→K)
    change x 3=p*1+q*1+r*1+1*1 at e
    rw [x3] at e
    linear_combination -e
  have mh := actual_normalized_front_D₃ ho ha hd hγ z 3
  change 3*mat B (fun j=>(x j)^2) 3-(x 3)^3=x 3*g 3+mat B g 3 at mh
  rw [front_head₃ tr dg,front_head₃ tr dg,x0,x1,x2,x3,g0,g1,g2] at mh
  have mixed : 3*(p+q*(1+u)^2+r*(1+2*u)^2+(1+a)^2)-(1+a)^3=
      (2+a)*g 3+p+arithmeticKappa u*q := by
    dsimp [p,q,r]
    linear_combination mh
  have ch := actual_normalized_cubic_seed_clock ho ha hd hγ 3
  change (x 3-1)*g 3=g 1*(mat B g 3-1*g 3) at ch
  rw [front_head₃ tr dg,x3,g0,g1,g2] at ch
  have clk : arithmeticKappa u*(p+arithmeticKappa u*q)=a*g 3 := by
    dsimp [p,q,r]
    linear_combination -ch
  have copy (ha0 : a=0 ∨ a=u) := SDIRKSevenHiddenScalar.headClone_scalar_rank
    near.first_ne kl cub ha0 rowsum g3 clk mixed
  constructor
  · intro old
    have az : a=0 := by
      have h := (xraw 3).trans (congrArg (z*·) old)
      rw [show z*γ=1 from inv_mul_cancel₀ hγ,x3] at h
      linear_combination h
    obtain ⟨p0,q0,r0⟩ := copy (Or.inl az)
    have p00 : A 3 0=0 := by
      rw [az] at p0
      exact (mul_eq_zero.mp p0).resolve_left (inv_ne_zero hγ)
    have q00 : A 3 1=0 := (mul_eq_zero.mp q0).resolve_left (inv_ne_zero hγ)
    have r00 : A 3 2=0 := (mul_eq_zero.mp r0).resolve_left (inv_ne_zero hγ)
    apply no_width_eight_literal_clone ho ha (fun i=>hd i ▸ hγ) (by decide : (3:Fin 8)≠0)
    intro f eq
    rw [front_head₃ ha hd,SDIRKSeven.head₀ ha hd,p00,q00,r00,eq]
    ring
  · intro old
    have au : a=u := by
      have h := (xraw 3).trans ((congrArg (z*·) old).trans (xraw 1).symm)
      rw [x3,x1] at h
      linear_combination h
    obtain ⟨pu,q0,r0⟩ := copy (Or.inr au)
    have p01 : A 3 0=A 1 0 := by
      apply mul_left_cancel₀ (inv_ne_zero hγ)
      change p=z*A 1 0
      rw [pu,au,near.firstTap,←mul_assoc,show z*γ=1 from inv_mul_cancel₀ hγ,one_mul]
    have q00 : A 3 1=0 := (mul_eq_zero.mp q0).resolve_left (inv_ne_zero hγ)
    have r00 : A 3 2=0 := (mul_eq_zero.mp r0).resolve_left (inv_ne_zero hγ)
    apply no_width_eight_literal_clone ho ha (fun i=>hd i ▸ hγ) (by decide : (3:Fin 8)≠1)
    intro f eq
    rw [front_head₃ ha hd,SDIRKSeven.head₁ ha hd,p01,q00,r00,eq]
    ring

theorem actual_clock_stable_double_pure (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) (st : CubicClockStable A) :
    CubicPureAt A 2 ∧ CubicPureAt A 3 := by
  have hp := (actual_stable_hidden_third_ingress ho ha hd hγ st).1
  obtain ⟨a,c⟩ := actual_fourth_distinct_head_of_pure_third ho ha hd hγ hp
  exact ⟨hp,actual_clock_stable_pure_off_head ho ha hd hγ st 3 a c⟩

#print axioms actual_normalized_front_D₃
#print axioms actual_normalized_cubic_seed_clock
#print axioms actual_fourth_distinct_head_of_pure_third
#print axioms actual_clock_stable_double_pure
end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
