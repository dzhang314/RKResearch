module
public import SDIRKSevenActualFrontRead
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! # The actual forward A/Z phase of an eight-stage strict SDIRK method

The original cubic defect is detected on the first two physical rows.
Its exact third-row evaluation forces the literal A/Z chronology, with
no assumption on any output weight or on reversed order. -/
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch FiniteRootedTree
open scoped Matrix BigOperators

noncomputable section

variable {K : Type*} [Field K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8 → K} {γ : K}

lemma front_head₂ (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (f : Fin 8 → K) :
    mat A f 2=A 2 0*f 0+A 2 1*f 1+γ*f 2 := by
  change (∑ j : Fin 8, A 2 j*f j)=_
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
  change A 2 0*f 0+(A 2 1*f 1+(A 2 2*f 2+
    ∑ j : Fin 5, A 2 j.succ.succ.succ*f j.succ.succ.succ))=_
  have z : (∑ j : Fin 5, A 2 j.succ.succ.succ*f j.succ.succ.succ)=0 := by
    apply Finset.sum_eq_zero
    intro j _
    have ht : (2:Fin 8)<j.succ.succ.succ := by change 2<j.val+1+1+1; omega
    rw [@ha (2:Fin 8) j.succ.succ.succ ht,zero_mul]
  rw [hd,z,add_zero]
  ring

lemma front_defect₃_apply (A : Matrix (Fin 8) (Fin 8) K) (i : Fin 8) :
    monomialStageDefect A 2 i=3*mat A (fun j => (nodes A j)^2) i-(nodes A i)^3 := by
  change ((2+1:ℕ):K)*mat A ((nodes A)^2) i-(nodes A i)^3=_
  rw [show ((2+1:ℕ):K)=3 by norm_num]
  rfl

/-- The native unnormalized cubic counterpart of the rear mixed-row
identity. No hypothesis about the literal third clock or about weights. -/
theorem actual_front_D₃_mixed (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) :
    monomialStageDefect A 2=diag (nodes A) (SDIRKSix.seed A)+mat A (SDIRKSix.seed A) := by
  apply sub_eq_zero.mp
  apply cubic_head_unique ho ha hd hγ
  · apply (zeroSpace A 3).sub_mem (monomialStageDefect_mem A 2)
    exact (zeroSpace A 3).add_mem (diag_zeroSpace A 2 (SDIRKSix.seed_zero A))
      (mat_zeroSpace ho 2 (by decide) (SDIRKSix.seed_zero A))
  · simp only [Pi.sub_apply,Pi.add_apply,diag_apply,front_defect₃_apply,
      head₀ ha hd,clock₀ ha hd,seed₀ ha hd]
    ring
  · simp only [Pi.sub_apply,Pi.add_apply,diag_apply,front_defect₃_apply,
      head₁ ha hd,clock₀ ha hd,clock₁ ha hd,seed₀ ha hd,seed₁ ha hd]
    ring

def frontFirstGap (γ : K) (A : Matrix (Fin 8) (Fin 8) K) : K := A 1 0/γ

def frontThirdGap (γ : K) (A : Matrix (Fin 8) (Fin 8) K) : K := (nodes A 2-γ)/γ

/-- The actual chronological row-2/column-1 tap after normalizing the diagonal. -/
def frontNearTap (γ : K) (A : Matrix (Fin 8) (Fin 8) K) : K := A 2 1/γ

abbrev frontQuad (γ : K) (A : Matrix (Fin 8) (Fin 8) K) (i : Fin 3) : K :=
  seed γ⁻¹ A (frontStage i)

lemma actual_front_clock₁ (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0) :
    nodes A 1=γ*(1+frontFirstGap γ A) := by
  rw [clock₁ ha hd]
  unfold frontFirstGap
  field_simp [hγ]
  ring

lemma actual_front_clock₂ (hγ : γ≠0) :
    nodes A 2=γ*(1+frontThirdGap γ A) := by
  unfold frontThirdGap
  field_simp [hγ]
  ring

structure FrontLocalReads (γ : K) (A : Matrix (Fin 8) (Fin 8) K) : Prop where
  first_ne : frontFirstGap γ A≠0
  firstTap : A 1 0=γ*frontFirstGap γ A
  outerTap : A 2 0=γ*(frontThirdGap γ A-frontNearTap γ A)
  nearTap : A 2 1=γ*frontNearTap γ A
  factor : frontNearTap γ A*frontFirstGap γ A*(2*frontFirstGap γ A-frontThirdGap γ A)=0
  seed0 : frontQuad γ A 0=1
  seed1 : frontQuad γ A 1=arithmeticKappa (frontFirstGap γ A)
  seed2 : frontQuad γ A 2=arithmeticKappa (frontThirdGap γ A)+2*frontNearTap γ A*frontFirstGap γ A
  clockLaw : frontThirdGap γ A*frontQuad γ A 2=frontQuad γ A 1*
      (frontThirdGap γ A+frontNearTap γ A*(frontQuad γ A 1-1))

theorem actual_front_local_reads (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) : FrontLocalReads γ A := by
  let u := frontFirstGap γ A
  let w := frontThirdGap γ A
  let r := frontNearTap γ A
  let g := SDIRKSix.seed A
  let q₁ := arithmeticKappa u
  let q₂ := arithmeticKappa w+2*r*u
  have un : u≠0 := div_ne_zero (first_tap_ne_zero ho ha hd hγ) hγ
  have a10 : A 1 0=γ*u := by
    change A 1 0=γ*(A 1 0/γ)
    field_simp [hγ]
  have a21 : A 2 1=γ*r := by
    change A 2 1=γ*(A 2 1/γ)
    field_simp [hγ]
  have c0 : nodes A 0=γ := clock₀ ha hd
  have c1 : nodes A 1=γ*(1+u) := actual_front_clock₁ ha hd hγ
  have c2 : nodes A 2=γ*(1+w) := actual_front_clock₂ hγ
  have sum20 : nodes A 2=A 2 0+A 2 1+γ := by
    have e := front_head₂ ha hd (1:Fin 8→K)
    change nodes A 2=A 2 0*(1:K)+A 2 1*(1:K)+γ*1 at e
    simpa only [mul_one] using e
  have a20 : A 2 0=γ*(w-r) := by linear_combination c2-sum20-a21
  have g0 : g 0=γ^2 := seed₀ ha hd
  have g1 : g 1=γ^2*q₁ := by
    change SDIRKSix.seed A 1=_
    rw [seed₁ ha hd,a10]
    unfold q₁ arithmeticKappa
    ring
  have g2 : g 2=γ^2*q₂ := by
    change 2*mat A (nodes A) 2-nodes A 2*nodes A 2=_
    rw [front_head₂ ha hd,c0,c1,c2,a20,a21]
    unfold q₂ arithmeticKappa
    ring
  have read0 : frontQuad γ A 0=1 := by
    change seed γ⁻¹ A 0=1
    rw [seed_scale]
    change (γ⁻¹)^2*g 0=1
    rw [g0]
    field_simp [hγ]
  have read1 : frontQuad γ A 1=q₁ := by
    change seed γ⁻¹ A 1=q₁
    rw [seed_scale]
    change (γ⁻¹)^2*g 1=q₁
    rw [g1]
    field_simp [hγ]
  have read2 : frontQuad γ A 2=q₂ := by
    change seed γ⁻¹ A 2=q₂
    rw [seed_scale]
    change (γ⁻¹)^2*g 2=q₂
    rw [g2]
    field_simp [hγ]
  have fact : r*u*(2*u-w)=0 := by
    have eq := congrFun (actual_front_D₃_mixed ho ha hd hγ) 2
    change monomialStageDefect A 2 2=nodes A 2*g 2+mat A g 2 at eq
    rw [front_defect₃_apply,front_head₂ ha hd,front_head₂ ha hd] at eq
    rw [c0,c1,c2,a20,a21,g0,g1,g2] at eq
    have e : (γ^3*2)*(r*u*(2*u-w))=0 := by
      unfold q₁ q₂ arithmeticKappa at eq
      linear_combination eq
    have two : (2:K)≠0 := by
      simpa only [Nat.cast_ofNat] using (ho.natCast_isUnit (n:=2) (by decide) (by decide)).ne_zero
    exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero (pow_ne_zero 3 hγ) two)
  have ctl : w*q₂=q₁*(w+r*(q₁-1)) := by
    have eq := congrFun (cubic_seed_clock ho ha hd hγ) 2
    change γ^2*(nodes A 2*g 2-γ*g 2)=g 1*(mat A g 2-γ*g 2) at eq
    rw [front_head₂ ha hd,c2,a20,a21,g0,g1,g2] at eq
    have e : γ^5*(w*q₂-q₁*(w+r*(q₁-1)))=0 := by linear_combination eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (pow_ne_zero 5 hγ))
  refine ⟨un,a10,a20,a21,fact,read0,read1,read2,?_⟩
  change w*frontQuad γ A 2=frontQuad γ A 1*(w+r*(frontQuad γ A 1-1))
  rwa [read1,read2]

private theorem no_tree_clone (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hn : ∀ i,A i i≠0) {i j : Fin 8} (neq : i≠j)
    (same : ∀ t : FiniteRootedTree, Φ t A i=Φ t A j) : False := by
  let L := (LinearMap.proj i : (Fin 8 → K) →ₗ[K] K)-LinearMap.proj j
  have inc : treeSpace A 5≤L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,_,rfl⟩
    exact sub_eq_zero.mpr (same t)
  rw [grade_five_top ho ha hn] at inc
  let e : Fin 8 → K := Pi.single i 1
  have h := LinearMap.mem_ker.mp (inc (show e∈(⊤:Submodule K (Fin 8→K)) from trivial))
  change e i-e j=0 at h
  simp [e,Ne.symm neq] at h

private theorem no_front_origin_clone (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) (a21 : A 2 1=0) (a20 : A 2 0=0) : False := by
  apply no_tree_clone ho ha (fun i => hd i ▸ hγ) (by decide : (2:Fin 8)≠0)
  intro t
  induction t with
  | leaf => rfl
  | butcherProduct r s hr hs =>
    change Φ r A 2*mat A (Φ s A) 2=Φ r A 0*mat A (Φ s A) 0
    simp only [front_head₂ ha hd,head₀ ha hd,a21,a20,zero_mul,zero_add,hr,hs]

private theorem no_front_second_clone (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) (a21 : A 2 1=0) (a20 : A 2 0=A 1 0) : False := by
  apply no_tree_clone ho ha (fun i => hd i ▸ hγ) (by decide : (2:Fin 8)≠1)
  intro t
  induction t with
  | leaf => rfl
  | butcherProduct r s hr hs =>
    change Φ r A 2*mat A (Φ s A) 2=Φ r A 1*mat A (Φ s A) 1
    simp only [front_head₂ ha hd,head₁ ha hd,a21,a20,zero_mul,add_zero,hr,hs]

structure FrontZeroPhase (γ : K) (A : Matrix (Fin 8) (Fin 8) K) : Prop where
  tapZero : frontNearTap γ A=0
  first_ne_one : frontFirstGap γ A≠1
  first_ne_two : frontFirstGap γ A≠2
  third : frontThirdGap γ A=2-frontFirstGap γ A
  seed0 : frontQuad γ A 0=1
  seed1 : frontQuad γ A 1=arithmeticKappa (frontFirstGap γ A)
  seed2 : frontQuad γ A 2=arithmeticKappa (frontFirstGap γ A)

structure FrontArithmeticPhase (γ : K) (A : Matrix (Fin 8) (Fin 8) K) : Prop where
  tapLive : frontNearTap γ A≠0
  third : frontThirdGap γ A=2*frontFirstGap γ A
  read : ArithmeticRead (frontFirstGap γ A) (frontNearTap γ A) (frontQuad γ A)

/-- Literal forward A/Z on the original tableau, including both zero-tap
clock alias exclusions. No condition on the individual output weights. -/
theorem actual_front_phase (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) : FrontZeroPhase γ A ∨ FrontArithmeticPhase γ A := by
  let u := frontFirstGap γ A
  let w := frontThirdGap γ A
  let r := frontNearTap γ A
  have rd := actual_front_local_reads ho ha hd hγ
  have un : u≠0 := rd.first_ne
  have law := rd.clockLaw
  rw [rd.seed1,rd.seed2] at law
  change w*(arithmeticKappa w+2*r*u)=arithmeticKappa u*(w+r*(arithmeticKappa u-1)) at law
  by_cases hz : r=0
  · have z21 : A 2 1=0 := by
      have h : A 2 1=γ*r := rd.nearTap
      rwa [hz,mul_zero] at h
    have outer : A 2 0=γ*w := by
      have h : A 2 0=γ*(w-r) := rd.outerTap
      rwa [hz,sub_zero] at h
    have wn : w≠0 := by
      intro z
      rw [z,mul_zero] at outer
      exact no_front_origin_clone ho ha hd hγ z21 outer
    have neq : w≠u := by
      intro z
      rw [z] at outer
      exact no_front_second_clone ho ha hd hγ z21 (outer.trans rd.firstTap.symm)
    have hit : w*(w-u)*(2-u-w)=0 := by
      rw [hz] at law
      unfold arithmeticKappa at law
      linear_combination law
    have ws : w=2-u := by
      have e := (mul_eq_zero.mp hit).resolve_left (mul_ne_zero wn (sub_ne_zero.mpr neq))
      linear_combination -e
    refine Or.inl ⟨hz,?_,?_,ws,rd.seed0,rd.seed1,?_⟩
    · intro h
      change u=1 at h
      apply neq
      rw [h] at ws ⊢
      linear_combination ws
    · intro h
      change u=2 at h
      apply wn
      rw [h] at ws
      linear_combination ws
    · rw [rd.seed2]
      change arithmeticKappa w+2*r*u=arithmeticKappa u
      rw [hz,ws]
      unfold arithmeticKappa
      ring
  · have eq : r*u*(2*u-w)=0 := rd.factor
    have wf : w=2*u := (sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (mul_ne_zero hz un))).symm
    rw [wf] at law
    have tap : arithmeticD u*r=2*u*(3*u-2) := by
      have e : u*(arithmeticD u*r-2*u*(3*u-2))=0 := by
        unfold arithmeticD arithmeticKappa at *
        linear_combination law
      exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left un)
    refine Or.inr ⟨hz,wf,⟨tap,rd.seed0,rd.seed1,?_⟩⟩
    rw [rd.seed2]
    change arithmeticKappa w+2*r*u=arithmeticKappa (2*u)+2*u*r
    rw [wf]
    ring

theorem frontNearTap_eq_tableau :
    frontNearTap γ A=(γ⁻¹ • A) 2 1 := by
  change A 2 1/γ=γ⁻¹*A 2 1
  exact div_eq_inv_mul _ _

/-- No assumed arithmetic clock progression is used to obtain the front
clock premise in the native A/A projection. -/
theorem actual_front_arithmetic_clocks_of_tap
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (hr : frontNearTap γ A≠0) (i : Fin 3) :
    clock γ⁻¹ A (frontStage i)=localClock (frontFirstGap γ A) i := by
  have ar := (actual_front_phase ho ha hd hγ).resolve_left (fun z => hr z.tapZero)
  rw [clock_scale]
  fin_cases i
  · change γ⁻¹*nodes A 0=1+((0:Fin 3).val:K)*frontFirstGap γ A
    rw [clock₀ ha hd,inv_mul_cancel₀ hγ,show (0:Fin 3).val=0 by decide,
      Nat.cast_zero,zero_mul,add_zero]
  · change γ⁻¹*nodes A 1=1+((1:Fin 3).val:K)*frontFirstGap γ A
    rw [actual_front_clock₁ ha hd hγ,show (1:Fin 3).val=1 by decide,Nat.cast_one,
      one_mul,←mul_assoc,inv_mul_cancel₀ hγ,one_mul]
  · change γ⁻¹*nodes A 2=1+(2:K)*frontFirstGap γ A
    rw [actual_front_clock₂ hγ,ar.third,←mul_assoc,inv_mul_cancel₀ hγ,one_mul]

#print axioms actual_front_D₃_mixed
#print axioms actual_front_local_reads
#print axioms actual_front_phase
#print axioms actual_front_arithmetic_clocks_of_tap

end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
