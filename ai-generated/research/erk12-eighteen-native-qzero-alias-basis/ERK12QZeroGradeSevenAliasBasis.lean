module
public import ERK12QZeroGradeSevenAliasData
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.CardinalPair

open Polynomial
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [CharZero K]

/-- The zero anchor and the five exact ordinary moments leave precisely
the two explicit, endpoint-preserving degree-seven aliases.
No assumption on order or signs of abscissae enters this scalar result. -/
theorem grade_seven_alias_of_five_moments {H : K[X]}
    (degree : H.natDegree ≤ 7) (origin : H.eval 0=0)
    (paid : ∀ i : Fin 5,(primitive (X^i.val*H)).eval 1=0) :
    ∃ a b : K,H=a•gradeSevenAliasFirst K+b•gradeSevenAliasSecond K := by
  let F := gradeSevenAliasFirst K
  let G := gradeSevenAliasSecond K
  let a : K := (H.coeff 7*(-55)-H.coeff 6*(132/7))/1452
  let b : K := (132*H.coeff 6+462*H.coeff 7)/1452
  let T := a•F+b•G
  let R := H-T
  obtain ⟨dF,dG⟩ := grade_seven_alias_degrees (K:=K)
  obtain ⟨f7,g7,f6,g6⟩ := grade_seven_alias_top_coefficients (K:=K)
  obtain ⟨f0,g0⟩ := grade_seven_alias_anchors (K:=K)
  have dT : T.natDegree ≤ 7 :=
    natDegree_add_le_of_le ((natDegree_smul_le a F).trans dF)
      ((natDegree_smul_le b G).trans dG)
  have c7 : T.coeff 7=H.coeff 7 := by
    simp only [T,coeff_add,smul_eq_C_mul,coeff_C_mul,F,G,f7,g7,a,b]
    ring
  have c6 : T.coeff 6=H.coeff 6 := by
    simp only [T,coeff_add,smul_eq_C_mul,coeff_C_mul,F,G,f6,g6,a,b]
    ring
  have rD : R.natDegree ≤ 5 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    change H.coeff i-T.coeff i=0
    by_cases h6 : i=6
    · rw [h6,c6,sub_self]
    by_cases h7 : i=7
    · rw [h7,c7,sub_self]
    have hh : 7 < i := by omega
    rw [coeff_eq_zero_of_natDegree_lt (degree.trans_lt hh),
      coeff_eq_zero_of_natDegree_lt (dT.trans_lt hh),sub_self]
  have r0 : R.eval 0=0 := by
    simp [R,T,F,G,origin,f0,g0]
  have rPay (i : Fin 5) : (primitive (X^i.val*R)).eval 1=0 := by
    have split : X^i.val*R=X^i.val*H-(a•(X^i.val*F)+b•(X^i.val*G)) := by
      simp only [R,T,smul_eq_C_mul]
      ring
    rw [split,map_sub,map_add,map_smul,map_smul,eval_sub,eval_add,eval_smul,eval_smul,
      paid i,show (primitive (X^i.val*F)).eval 1=0 from grade_seven_alias_first_moment i,
      show (primitive (X^i.val*G)).eval 1=0 from grade_seven_alias_second_moment i]
    simp
  obtain ⟨L,lr⟩ := (Polynomial.X_dvd_iff.mpr (by rwa [coeff_zero_eq_eval_zero]) : X ∣ R)
  have zero : R=0 := by
    by_cases lz : L=0
    · simp [lr,lz]
    have dl : L.natDegree ≤ 4 := by
      rw [lr,natDegree_X_mul lz] at rD
      omega
    have found : L=0 := by
      apply NativeMoments.x_moments_detect dl
      intro i
      rw [←lr]
      exact rPay i
    exact (lz found).elim
  exact ⟨a,b,sub_eq_zero.mp zero⟩

/-- Cancel the single primitive alias coefficient at any two genuine fixed
roots. Neither primitive value is required to be nonzero for this comparison. -/
theorem grade_seven_alias_root_cross {H : K[X]} {a b : K}
    (degree : H.natDegree ≤ 7) (origin : H.eval 0=0)
    (paid : ∀ i : Fin 5,(primitive (X^i.val*H)).eval 1=0)
    (ar : originalLobattoClockD a=0) (br : originalLobattoClockD b=0) :
    H.eval a*(primitive (X*fixedLobattoFive K)).eval b-
      H.eval b*(primitive (X*fixedLobattoFive K)).eval a=0 := by
  obtain ⟨u,v,e⟩ := grade_seven_alias_of_five_moments degree origin paid
  have first_at (x : K) (hx : originalLobattoClockD x=0) :
      (gradeSevenAliasFirst K).eval x=0 := by
    rw [grade_seven_alias_first_eq,eval_mul,eval_mul,fixed_lobatto_five_eval,hx,mul_zero,mul_zero]
  rw [e,eval_add,eval_add,eval_smul,eval_smul,eval_smul,eval_smul,
    first_at a ar,first_at b br,grade_seven_alias_second_eq]
  simp only [smul_eq_mul]
  ring

#print axioms grade_seven_alias_of_five_moments
#print axioms grade_seven_alias_root_cross

end
end RKResearch.Certified.Graded.ERK12.CardinalPair
end
