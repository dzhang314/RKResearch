module
public import SDIRKSevenVisibleGhostRank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch
open RKResearch.Certified.Graded
open scoped Matrix

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}

def pureThirdPolynomial (u : K) : K := 4*u^3-12*u^2+3*u+2

/-- One of the three literal active head clocks, or the paid pure-third
head equation. The four scalar tests are enough on the AA chart. -/
structure VisibleGhostAAContact (z u v : K) : Prop where
  horizon : z≠0
  rearKappa : arithmeticKappa v=0
  q : causalQ z (arithmeticCoeffs u) (arithmeticCoeffs v)=0
  p : causalP z (arithmeticCoeffs u) (arithmeticCoeffs v)=0
  head : z=2 ∨ z=2+u ∨ z=2+2*u ∨ pureThirdPolynomial u=0

omit [CharZero K] in
private theorem terminal_normalize (hγ : γ≠0) {x : K} (e : γ*x=1-γ) : γ⁻¹=1+x := by
  have h : (1:K)=γ*(1+x) := by linear_combination -e
  calc
    γ⁻¹=γ⁻¹*1 := (mul_one _).symm
    _=γ⁻¹*(γ*(1+x)) := congrArg (γ⁻¹*·) h
    _=1+x := by rw [←mul_assoc,inv_mul_cancel₀ hγ,one_mul]

omit [CharZero K] in
/-- The actual third-row seed and clock law yield the cubic without
assuming a third nonzero weight or any luck with the middle pivot. -/
theorem actual_pure_third_contact_of_A
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (hf : frontNearTap γ A≠0) (ku : arithmeticKappa (frontFirstGap γ A)≠0)
    (g2 : SDIRKSix.seed A 2=0) : pureThirdPolynomial (frontFirstGap γ A)=0 := by
  let u := frontFirstGap γ A
  let t := frontNearTap γ A
  have f := actual_front_local_reads ho ha hd hγ
  have a := (actual_front_phase ho ha hd hγ).resolve_left (fun z=>hf z.tapZero)
  have e : frontQuad γ A 2=0 := by
    change seed γ⁻¹ A 2=0
    rw [seed_scale]
    change (γ⁻¹)^2*SDIRKSix.seed A 2=0
    rw [g2,mul_zero]
  have h := f.clockLaw
  rw [e,f.seed1,a.third,mul_zero] at h
  change 0=arithmeticKappa u*(2*u+t*(arithmeticKappa u-1)) at h
  have h0 := (mul_eq_zero.mp h.symm).resolve_left ku
  have h1 := f.seed2
  rw [e,a.third] at h1
  change 0=arithmeticKappa (2*u)+2*t*u at h1
  unfold arithmeticKappa at h0 h1
  have ut : u*(t*(u-2)-2)=0 := by linear_combination -h0
  have tap := (mul_eq_zero.mp ut).resolve_left f.first_ne
  unfold pureThirdPolynomial
  change 4*u^3-12*u^2+3*u+2=0
  linear_combination (u-2)*h1+2*u*tap

/-- Both live taps are *actual* premises only for this scalar branch.
The separate phase dispatcher goes directly from raw zeros to mixed/ZZ. -/
theorem actual_visible_ghost_AA_contact
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (vis : weightedSeed A b≠0) (hm : 0<(ghostSet b).card)
    (hf : frontNearTap γ A≠0) (hr : rearNearTap γ A b≠0) :
    VisibleGhostAAContact γ⁻¹ (frontFirstGap γ A) (rearFirstGap γ A) := by
  let u := frontFirstGap γ A
  let v := rearFirstGap γ A
  let z := γ⁻¹
  have t := actual_visible_ghost_tail ho ha hd hγ vis hm
  have cp := actual_causal_QP ho ha hd hγ true true hf ⟨t.b5,hr⟩
  change causalQ z (causalPhaseCoeffs u true) (causalPhaseCoeffs v true)=0 ∧
    causalP z (causalPhaseCoeffs u true) (causalPhaseCoeffs v true)=0 at cp
  rw [A_causal_coeffs,A_causal_coeffs] at cp
  refine ⟨inv_ne_zero hγ,t.kappa,cp.1,cp.2,?_⟩
  by_cases ku : arithmeticKappa u=0
  · exact Or.inl (actual_kappa_zero_front_forces_rear ho ha hd hγ vis ku).1
  have c7 := (terminal_chronology ho ha hd hγ).2.2.1
  by_cases b0 : b 0=0
  · by_cases b1 : b 1=0
    · have b2 : b 2≠0 := by
        intro w
        have inc : ({0,1,2}:Finset (Fin 8))⊆ghostSet b := by
          intro i hi
          simp only [Finset.mem_insert,Finset.mem_singleton] at hi
          rcases hi with rfl|rfl|rfl
          exacts [mem_ghostSet.mpr b0,mem_ghostSet.mpr b1,mem_ghostSet.mpr w]
        have n := Finset.card_le_card inc
        have q : ({0,1,2}:Finset (Fin 8)).card=3 := by decide
        rw [q] at n
        have bound := t.count
        omega
      by_cases g2 : SDIRKSix.seed A 2=0
      · exact Or.inr (Or.inr (Or.inr (actual_pure_third_contact_of_A ho ha hd hγ hf ku g2)))
      · have a := (actual_front_phase ho ha hd hγ).resolve_left (fun f=>hf f.tapZero)
        have e := (t.atTerminal 2 b2 g2).trans c7
        rw [actual_front_clock₂ hγ,a.third] at e
        have n := terminal_normalize hγ e
        exact Or.inr (Or.inr (Or.inl (n.trans (by ring))))
    · have g1 : SDIRKSix.seed A 1≠0 := by
        intro e
        have p := (actual_front_local_reads ho ha hd hγ).seed1
        change seed γ⁻¹ A 1=arithmeticKappa u at p
        rw [seed_scale] at p
        change (γ⁻¹)^2*SDIRKSix.seed A 1=arithmeticKappa u at p
        rw [e,mul_zero] at p
        exact ku p.symm
      have e := (t.atTerminal 1 b1 g1).trans c7
      rw [actual_front_clock₁ ha hd hγ] at e
      have n := terminal_normalize hγ e
      exact Or.inr (Or.inl (n.trans (by ring)))
  · have e := (t.atTerminal 0 b0 (by rw [SDIRKSeven.seed₀ ha hd]; exact pow_ne_zero 2 hγ)).trans c7
    rw [SDIRKSeven.clock₀ ha hd] at e
    have n := terminal_normalize hγ (x:=1) (by simpa only [mul_one] using e)
    exact Or.inl (n.trans (by norm_num))

#print axioms actual_pure_third_contact_of_A
#print axioms actual_visible_ghost_AA_contact
end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
