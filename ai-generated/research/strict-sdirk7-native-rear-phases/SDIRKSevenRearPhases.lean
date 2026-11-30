module
public import SDIRKSevenRearNoClones
public import SDIRKSevenActualRearRead
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! # The actual rear A/Z split on three live terminal rows

The reflected spacing is concluded, not assumed. The only external
weight guard is original slot five; the last two are native theorems.
Neither ordinary reversed order nor a live quadratic seed is needed. -/
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch
open scoped Matrix BigOperators

noncomputable section

variable {K : Type*} [Field K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8 → K} {γ : K}

def rearFirstGap (γ : K) (A : Matrix (Fin 8) (Fin 8) K) : K :=
  (nodes A 7-nodes A 6)/γ

def rearThirdGap (γ : K) (A : Matrix (Fin 8) (Fin 8) K) : K :=
  (nodes A 7-nodes A 5)/γ

/-- The reversed row-2/column-1 entry, using only the two actual local weights. -/
def rearNearTap (γ : K) (A : Matrix (Fin 8) (Fin 8) K) (b : Fin 8 → K) : K :=
  (A 6 5*b 6)/(γ*b 5)

/-- The true rear local quadratic comes from the reflected row itself.
It does not normalize by the original seed or by any nonterminal weight. -/
def rearQuad (γ : K) (A : Matrix (Fin 8) (Fin 8) K) (b : Fin 8 → K) (i : Fin 3) : K :=
  reflectedD₂ A b (rearStage i)/(b (rearStage i)*γ^2)

structure RearLocalReads (γ : K) (A : Matrix (Fin 8) (Fin 8) K) (b : Fin 8 → K) : Prop where
  first_ne : rearFirstGap γ A≠0
  terminalTap : A 7 6*b 7=γ*b 6*rearFirstGap γ A
  outerTap : A 7 5*b 7=γ*b 5*(rearThirdGap γ A-rearNearTap γ A b)
  factor : rearNearTap γ A b*rearFirstGap γ A*(2*rearFirstGap γ A-rearThirdGap γ A)=0
  seed0 : rearQuad γ A b 0=1
  seed1 : rearQuad γ A b 1=arithmeticKappa (rearFirstGap γ A)
  seed2 : rearQuad γ A b 2=arithmeticKappa (rearThirdGap γ A)+2*rearNearTap γ A b*rearFirstGap γ A
  clockLaw :
    rearThirdGap γ A*rearQuad γ A b 2 = rearQuad γ A b 1*
      (rearThirdGap γ A+rearNearTap γ A b*(rearQuad γ A b 1-1))

private lemma first_gap_mul (hγ : γ≠0) :
    nodes A 7-nodes A 6=γ*rearFirstGap γ A := by
  unfold rearFirstGap
  field_simp [hγ]

private lemma third_gap_mul (hγ : γ≠0) :
    nodes A 7-nodes A 5=γ*rearThirdGap γ A := by
  unfold rearThirdGap
  field_simp [hγ]

/-- Paid clock and cubic identities through the actual weighted suffix.
No off-suffix division is introduced in this calculation. -/
theorem actual_rear_local_reads (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) (b5 : b 5≠0) : RearLocalReads γ A b := by
  let v := rearFirstGap γ A
  let w := rearThirdGap γ A
  let r := rearNearTap γ A b
  let Q := reflectedD₂ A b
  let q₁ := arithmeticKappa v
  let q₂ := arithmeticKappa w+2*r*v
  have hn (i : Fin 8) : A i i≠0 := hd i ▸ hγ
  obtain ⟨b7,b6,_,distinct,link⟩ := terminal_chronology ho ha hd hγ
  have first : v≠0 := div_ne_zero (sub_ne_zero.mpr distinct) hγ
  have eV : nodes A 7-nodes A 6=γ*v := first_gap_mul hγ
  have eW : nodes A 7-nodes A 5=γ*w := third_gap_mul hγ
  obtain ⟨y₇,y₆⟩ := reflected_terminal_clocks ho ha hd hγ
  have y7 : reflectedClock A 7=γ := y₇
  have y6 : reflectedClock A 6=γ*(1+v) := by
    rw [y₆,eV]
    ring
  have y5 : reflectedClock A 5=γ*(1+w) := by
    change 1-nodes A 5=γ*(1+w)
    change 1-nodes A 7=γ at y7
    linear_combination y7+eW
  have tV : A 7 6*b 7=γ*b 6*v := by
    rw [eV] at link
    linear_combination link
  have tap : A 6 5*b 6=γ*b 5*r := by
    have eq := (div_mul_cancel₀ (A 6 5*b 6) (mul_ne_zero hγ b5))
    change r*(γ*b 5)=A 6 5*b 6 at eq
    linear_combination -eq
  have outer : A 7 5*b 7=γ*b 5*(w-r) := by
    have e := actual_adjoint_clock ho ha hn 5
    rw [adjoint_at_third_last ha hd,y5,tap] at e
    linear_combination e
  have act (m₀ m₁ m₂ : K) :
      γ*(b 5*m₂)+A 6 5*(b 6*m₁)+A 7 5*(b 7*m₀)=
        γ*b 5*(m₂+r*m₁+(w-r)*m₀) := by
    calc
      _ = γ*b 5*m₂+(A 6 5*b 6)*m₁+(A 7 5*b 7)*m₀ := by ring
      _ = _ := by rw [tap,outer]; ring
  have κ : γ^2+2*γ*(nodes A 7-nodes A 6)-(nodes A 7-nodes A 6)^2=γ^2*q₁ := by
    rw [eV]
    unfold q₁ arithmeticKappa
    ring
  obtain ⟨Q₇,Q₆⟩ := reflectedD₂_terminal_reads ho ha hd hγ
  have Q7 : Q 7=b 7*(γ^2*(1:K)) := by
    rw [mul_one]
    exact Q₇
  have Q6 : Q 6=b 6*(γ^2*q₁) := by
    change Q 6=b 6*(γ^2+2*γ*(nodes A 7-nodes A 6)-(nodes A 7-nodes A 6)^2) at Q₆
    rwa [κ] at Q₆
  have Q5 : Q 5=b 5*(γ^2*q₂) := by
    change reflectedStageRow A b 1 5=_
    rw [reflectedStageRow_one_apply,adjoint_at_third_last ha hd,diag_apply,diag_apply,diag_apply]
    rw [y5,y6,y7,act γ (γ*(1+v)) (γ*(1+w))]
    unfold q₂ arithmeticKappa
    ring
  have read0 : rearQuad γ A b 0=1 := by
    change Q 7/(b 7*γ^2)=1
    rw [Q7,mul_one,div_self (mul_ne_zero b7 (pow_ne_zero 2 hγ))]
  have read1 : rearQuad γ A b 1=q₁ := by
    change Q 6/(b 6*γ^2)=q₁
    rw [Q6]
    field_simp [hγ,b6]
  have read2 : rearQuad γ A b 2=q₂ := by
    change Q 5/(b 5*γ^2)=q₂
    rw [Q5]
    field_simp [hγ,b5]
  have fact : r*v*(2*v-w)=0 := by
    have e := congrFun (actual_D₃_mixed ho ha hd hγ) 5
    change reflectedD₃ A b 5=reflectedClock A 5*Q 5+mat A.transpose Q 5 at e
    rw [reflectedD₃_apply,adjoint_at_third_last ha hd,adjoint_at_third_last ha hd] at e
    rw [y5,y6,y7,act (γ^2) ((γ*(1+v))^2) ((γ*(1+w))^2),Q5,Q6,Q7,
      act (γ^2*(1:K)) (γ^2*q₁) (γ^2*q₂)] at e
    have h : (γ^3*b 5*2)*(r*v*(2*v-w))=0 := by
      unfold q₁ q₂ arithmeticKappa at e
      linear_combination e
    have two : (2:K)≠0 := by
      simpa only [Nat.cast_ofNat] using (ho.natCast_isUnit (n:=2) (by decide) (by decide)).ne_zero
    exact (mul_eq_zero.mp h).resolve_left
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hγ) b5) two)
  have law : w*q₂=q₁*(w+r*(q₁-1)) := by
    have e := congrFun (actual_D₂_clock ho ha hd hγ) 5
    change γ^2*(reflectedClock A 5*Q 5-γ*Q 5)=
      (γ^2+2*γ*(nodes A 7-nodes A 6)-(nodes A 7-nodes A 6)^2)*
        (mat A.transpose Q 5-γ*Q 5) at e
    rw [adjoint_at_third_last ha hd,y5,κ,Q5,Q6,Q7,
      act (γ^2*(1:K)) (γ^2*q₁) (γ^2*q₂)] at e
    have eq : (γ^5*b 5)*(w*q₂-q₁*(w+r*(q₁-1)))=0 := by linear_combination e
    exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (mul_ne_zero (pow_ne_zero 5 hγ) b5))
  refine ⟨first,tV,outer,fact,read0,read1,read2,?_⟩
  change w*rearQuad γ A b 2=rearQuad γ A b 1*(w+r*(rearQuad γ A b 1-1))
  rwa [read1,read2]

structure RearZeroPhase (γ : K) (A : Matrix (Fin 8) (Fin 8) K) (b : Fin 8 → K) : Prop where
  tapZero : rearNearTap γ A b=0
  first_ne_one : rearFirstGap γ A≠1
  first_ne_two : rearFirstGap γ A≠2
  third : rearThirdGap γ A=2-rearFirstGap γ A
  seed0 : rearQuad γ A b 0=1
  seed1 : rearQuad γ A b 1=arithmeticKappa (rearFirstGap γ A)
  seed2 : rearQuad γ A b 2=arithmeticKappa (rearFirstGap γ A)

structure RearArithmeticPhase (γ : K) (A : Matrix (Fin 8) (Fin 8) K) (b : Fin 8 → K) : Prop where
  tapLive : rearNearTap γ A b≠0
  third : rearThirdGap γ A=2*rearFirstGap γ A
  read : ArithmeticRead (rearFirstGap γ A) (rearNearTap γ A b) (rearQuad γ A b)

/-- Actual chronology: the rear tap decides Z or A. Both mathematical
clone guards in Z are proved on the literal original suffix. -/
theorem actual_rear_phase (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) (b5 : b 5≠0) :
    RearZeroPhase γ A b ∨ RearArithmeticPhase γ A b := by
  let v := rearFirstGap γ A
  let w := rearThirdGap γ A
  let r := rearNearTap γ A b
  have rd := actual_rear_local_reads ho ha hd hγ b5
  have vn : v≠0 := rd.first_ne
  have eV : nodes A 7-nodes A 6=γ*v := first_gap_mul hγ
  have eW : nodes A 7-nodes A 5=γ*w := third_gap_mul hγ
  obtain ⟨b7,b6,_,_,_⟩ := terminal_chronology ho ha hd hγ
  have law := rd.clockLaw
  rw [rd.seed1,rd.seed2] at law
  change w*(arithmeticKappa w+2*r*v)=arithmeticKappa v*(w+r*(arithmeticKappa v-1)) at law
  by_cases hz : r=0
  · have z65 : A 6 5=0 := by
      have t := (div_eq_iff (mul_ne_zero hγ b5)).mp hz
      exact (mul_eq_zero.mp (by simpa only [zero_mul] using t)).resolve_right b6
    have outer : A 7 5*b 7=γ*b 5*w := by
      have a : A 7 5*b 7=γ*b 5*(w-r) := rd.outerTap
      rwa [hz,sub_zero] at a
    have wn : w≠0 := by
      intro z
      rw [z,mul_zero] at eW outer
      have c : nodes A 5=nodes A 7 := (sub_eq_zero.mp eW).symm
      exact no_rear_origin_clone ho ha hd hγ c z65 ((mul_eq_zero.mp outer).resolve_right b7)
    have neq : w≠v := by
      intro z
      rw [z] at eW outer
      have c : nodes A 5=nodes A 6 := by linear_combination eV-eW
      have e := rd.terminalTap
      change A 7 6*b 7=γ*b 6*v at e
      have same : b 6*A 7 5=b 5*A 7 6 := by
        apply mul_right_cancel₀ b7
        linear_combination (b 6)*outer-(b 5)*e
      exact no_rear_penultimate_clone ho ha hd hγ c z65 same
    have hit : w*(w-v)*(2-v-w)=0 := by
      rw [hz] at law
      unfold arithmeticKappa at law
      linear_combination law
    have ws : w=2-v := by
      have e := (mul_eq_zero.mp hit).resolve_left (mul_ne_zero wn (sub_ne_zero.mpr neq))
      linear_combination -e
    refine Or.inl ⟨hz,?_,?_,ws,rd.seed0,rd.seed1,?_⟩
    · intro h
      change v=1 at h
      apply neq
      rw [h] at ws ⊢
      linear_combination ws
    · intro h
      change v=2 at h
      apply wn
      rw [h] at ws
      linear_combination ws
    · rw [rd.seed2]
      change arithmeticKappa w+2*r*v=arithmeticKappa v
      rw [hz,ws]
      unfold arithmeticKappa
      ring
  · have eq : r*v*(2*v-w)=0 := rd.factor
    have wf : w=2*v := (sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (mul_ne_zero hz vn))).symm
    rw [wf] at law
    have tap : arithmeticD v*r=2*v*(3*v-2) := by
      have e : v*(arithmeticD v*r-2*v*(3*v-2))=0 := by
        unfold arithmeticD arithmeticKappa at *
        linear_combination law
      exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left vn)
    refine Or.inr ⟨hz,wf,⟨tap,rd.seed0,rd.seed1,?_⟩⟩
    rw [rd.seed2]
    change arithmeticKappa w+2*r*v=arithmeticKappa (2*v)+2*v*r
    rw [wf]
    ring

/-- The actual weighted-transpose tap agrees with its local expression. -/
theorem rearNearTap_eq_tableau (hγ : γ≠0) (b5 : b 5≠0) :
    rearNearTap γ A b=rearTableau γ⁻¹ A b 2 1 := by
  change (A 6 5*b 6)/(γ*b 5)=γ⁻¹*A 6 5*b 6/b 5
  field_simp [hγ,b5]

/-- The live rear tap earns exactly the arithmetic clock premise used
by the earlier native border-certificate join. -/
theorem actual_rear_arithmetic_clocks_of_tap
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (b5 : b 5≠0) (hr : rearNearTap γ A b≠0) (i : Fin 3) :
    clock γ⁻¹ A (rearStage i)=γ⁻¹-1-(i.val:K)*rearFirstGap γ A := by
  have ar : RearArithmeticPhase γ A b := (actual_rear_phase ho ha hd hγ b5).resolve_left
    (fun z => hr z.tapZero)
  have c7 := (terminal_chronology ho ha hd hγ).2.2.1
  rw [clock_scale]
  fin_cases i
  · change γ⁻¹*nodes A 7=γ⁻¹-1-((0:Fin 3).val:K)*rearFirstGap γ A
    rw [show (0:Fin 3).val=0 by decide,Nat.cast_zero,c7,mul_sub,
      inv_mul_cancel₀ hγ,zero_mul,sub_zero,mul_one]
  · change γ⁻¹*nodes A 6=γ⁻¹-1-((1:Fin 3).val:K)*rearFirstGap γ A
    unfold rearFirstGap
    rw [show (1:Fin 3).val=1 by decide,Nat.cast_one,one_mul,div_eq_mul_inv,c7]
    linear_combination -(inv_mul_cancel₀ hγ)
  · change γ⁻¹*nodes A 5=γ⁻¹-1-(2:K)*rearFirstGap γ A
    rw [←ar.third]
    unfold rearThirdGap
    rw [div_eq_mul_inv,c7]
    linear_combination -(inv_mul_cancel₀ hγ)

#print axioms actual_rear_local_reads
#print axioms actual_rear_phase
#print axioms actual_rear_arithmetic_clocks_of_tap

end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
