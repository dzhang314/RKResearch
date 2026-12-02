module
public import ERK12WidthEighteenMinimumLiteralMomentPayment
public import ERK12WidthEighteenMinimumRetainedAdjoints
public import ERK12WidthEighteenAffineJoin
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Polynomial RKCert.Endpoint ERK11BudgetFive ERK12.ProtectedPools
open scoped Matrix BigOperators Classical
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→ K}

private theorem minimum_retained_quadratic_correction_degree {P H : K[X]}
    (pd : P.degree< (3:WithBot ℕ)) (hd : H.degree< (3:WithBot ℕ)) :
    (quadraticCorrection P H).degree< (3:WithBot ℕ) := by
  apply (degree_sub_le _ _).trans_lt
  apply max_lt_iff.mpr
  constructor
  · exact (degree_add_le _ _).trans_lt
      (max_lt_iff.mpr ⟨(degree_smul_le _ _).trans_lt hd,pd⟩)
  · exact (degree_X_pow_le 2).trans_lt (by decide)

/-- No unproved affine h-pivot guard: two actual retained exterior donor
roots and original reverse propagation rule out its vanishing.
Only the paid restriction is used on the six positions. -/
theorem actual_minimum_retained_affine_pivot
    (strict : ∀ i k,i≤ k → A i k=0) (ho : HasOrder 12 A b)
    {t : Fin 18} (D : MinimumAlignedDelayed A b t) (P : MinimumProtectedAligned A b t)
    (Q : SharpPaidRetraction A b) {cut : Fin 18} (C : SharpRetainedCut Q.kept cut)
    (other : quadraticSeed A b (sharpSixEmbed C 3)≠0)
    (diff : reflectedClock A (sharpSixEmbed C 3)≠reflectedClock A (sharpSixEmbed C 4)) :
    let e := sharpSixEmbed C
    let M := physicalSliceMatrix e Q.reduced
    let y := readPhysical e (reflectedClock A)
    let h := readPhysical e (quadraticSeed A b)
    ∃ L : K[X],L.degree< (2:WithBot ℕ) ∧ L≠0 ∧
      mat M.transpose h=clockWeightedPolynomial h y L ∧ L.eval (y 4)=0 := by
  dsimp only
  let e := sharpSixEmbed C
  let M := physicalSliceMatrix e Q.reduced
  let Y := reflectedClock A
  let H := quadraticSeed A b
  let y := readPhysical e Y
  let h := readPhysical e H
  let w := readPhysical e b
  obtain ⟨ep,et⟩ := minimum_retained_six_embed_protected P C
  have pen : y 4=Y penultimate18 := by change Y (e 4)=_; rw [ep]
  have liveH : h 4≠0 := by change H (e 4)≠0; rw [ep]; exact P.penHLive
  have endH : h 5=0 := by change H (e 5)=0; rw [et]; exact P.terminalH
  have endY : y 5=0 := by change Y (e 5)=0; rw [et]; exact P.terminal
  obtain ⟨L,deg,root,oldH,slotH⟩ := actual_minimum_retained_newton_h strict D P Q C 0 (by decide)
  have hW : clockWeightedPower H Y 0=H := by ext i; simp [clockWeightedPower,clockWeightedRow]
  have hw : clockWeightedPower h y 0=h := by ext i; simp [clockWeightedPower,clockWeightedRow]
  change mat A.transpose (clockWeightedPower H Y 0)=clockWeightedPolynomial H Y L at oldH
  change mat M.transpose (clockWeightedPower h y 0)=clockWeightedPolynomial h y L at slotH
  rw [hW] at oldH
  rw [hw] at slotH
  refine ⟨L,deg,?_,slotH,by
    change L.eval (y 4)=0
    rw [pen]
    exact root⟩
  intro gone
  have zeroOld : mat A.transpose H=0 := by
    rw [oldH,gone]
    ext i
    simp [clockWeightedPolynomial,clockWeightedRow]
  have zeroSlot : mat M.transpose h=0 := by
    rw [slotH,gone]
    ext i
    simp [clockWeightedPolynomial,clockWeightedRow]
  obtain ⟨P₂,deg₂,root₂,old₂,slot₂⟩ :=
    actual_minimum_retained_newton_b strict D P Q C 2 (by decide) (by decide)
  obtain ⟨P₃,deg₃,root₃,old₃,slot₃⟩ :=
    actual_minimum_retained_newton_b strict D P Q C 3 (by decide) (by decide)
  obtain ⟨L₂,degL,rootL,oldL,slotL⟩ :=
    actual_minimum_retained_newton_h strict D P Q C 1 (by decide)
  let R := quadraticCorrection P₃ L₂
  have dR : R.degree< (3:WithBot ℕ) := minimum_retained_quadratic_correction_degree deg₃ degL
  have penRoot : R.eval (Y penultimate18)=0 := by
    change L₂.eval (Y penultimate18)=0 at rootL
    change P₃.eval (Y penultimate18)=(Y penultimate18)^2 at root₃
    simp only [R,quadraticCorrection,eval_sub,eval_add,eval_smul,smul_eq_mul,eval_pow,eval_X,
      rootL,root₃,mul_zero,zero_add,sub_self]
  have B1 : (2:K)•mat M.transpose (fun i=>y i*w i)=quadraticShadow w y h := by
    refine (actual_minimum_retained_quadratic_adjoint strict D P Q C).trans ?_
    funext i
    exact add_comm _ _
  have B2 : (3:K)•mat M.transpose (fun i=>y i^2*w i)=
      (fun i=>y i^3*w i+P₂.eval (y i)*h i) := slot₂
  have Zold := quadratic_shadow_correction_eq (A:=A) (b:=b) (y:=Y) (h:=H)
    (P:=P₃) (L:=L₂) old₃ oldL
  have Zslot := quadratic_shadow_correction_eq (A:=M) (b:=w) (y:=y) (h:=h)
    (P:=P₃) (L:=L₂) slot₃ slotL
  have pTwoAtPen : P₂.eval (Y penultimate18)=Y penultimate18 := by
    change P₂.eval (Y penultimate18)=(Y penultimate18)^1 at root₂
    rwa [pow_one] at root₂
  obtain ⟨aLive,pTwo,nearRoot⟩ := raw_zero_affine_two_donor_calibration
    (physicalSliceMatrix_strict e (Q.reduced_strict strict)) endY endH liveH other diff
    zeroSlot B1 P₂ R deg₂ (by rw [pen];exact pTwoAtPen) B2 Zslot
  have gEq : (3:K)•mat A.transpose (quadraticShadow b Y H)=diag Y (quadraticShadow b Y H) := by
    change (3:K)•mat A.transpose (H+clockWeightedPower b Y 2)=_
    rw [map_add,zeroOld,zero_add]
    change (3:K)•mat A.transpose (clockWeightedPower b Y 2)=_ at old₂
    rw [old₂,pTwo]
    ext i
    simp only [clockWeightedPower,clockWeightedPolynomial,clockWeightedRow,quadraticShadow,
      eval_X,diag_apply,Pi.add_apply]
    ring
  have penLive : Y penultimate18≠0 := P.penOffUnit
  exact raw_original_affine_zero_impossible strict b Y H R dR aLive penLive
    (fun eq=>diff (eq.trans pen.symm)) nearRoot penRoot gEq Zold
    (actual_minimum_original_hY_moment ho D)
    (actual_original_reflected_power_sum_nonzero ho 3 (by decide))

#print axioms actual_minimum_retained_affine_pivot

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
