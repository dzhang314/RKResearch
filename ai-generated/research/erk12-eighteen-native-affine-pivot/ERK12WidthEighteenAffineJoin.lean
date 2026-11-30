module
public import ERK12WidthEighteenNewtonRowTransfer
public import ERK12RawAffineZeroCalibration
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Polynomial RKCert.Endpoint ERK12.ProtectedPools
open scoped Matrix BigOperators Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

private theorem constant_eq_one_of_one_read {P : K[X]} {x : K}
    (degree : P.degree<(1:WithBot ℕ)) (test : P.eval x=1) : P=1 := by
  classical
  apply sub_eq_zero.mp
  apply eq_zero_of_degree_lt_of_eval_finset_eq_zero ({x}:Finset K)
  · rw [Finset.card_singleton]
    exact (degree_sub_le P 1).trans_lt (max_lt_iff.mpr ⟨degree,by simp⟩)
  · intro a hz
    rw [Finset.mem_singleton.mp hz,eval_sub,test,eval_one,sub_self]

abbrev quadraticCorrection (P H : K[X]) : K[X] := (4:K)•H+P-X^2

private theorem quadraticCorrection_degree {P H : K[X]}
    (pd : P.degree<(3:WithBot ℕ)) (hd : H.degree<(3:WithBot ℕ)) :
    (quadraticCorrection P H).degree<(3:WithBot ℕ) := by
  apply (degree_sub_le _ _).trans_lt
  apply max_lt_iff.mpr
  constructor
  · exact (degree_add_le _ _).trans_lt
      (max_lt_iff.mpr ⟨(degree_smul_le _ _).trans_lt hd,pd⟩)
  · exact (degree_X_pow_le 2).trans_lt (by decide)

private theorem shadow_power_sum {s : ℕ} (b y h : Fin s→K) :
    diag y (quadraticShadow b y h)=clockWeightedPower h y 1+clockWeightedPower b y 3 := by
  ext i
  simp only [quadraticShadow,clockWeightedPower,clockWeightedRow,diag_apply,Pi.add_apply,pow_one]
  ring

/-- Both actual and transported rows satisfy the same correction
equation. The sole input is their literal primitive row equalities. -/
theorem quadratic_shadow_correction_eq {s : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b y h : Fin s→K} {P L : K[X]}
    (b3 : (4:K) • mat A.transpose (clockWeightedPower b y 3)=
      clockWeightedPower b y 4+clockWeightedPolynomial h y P)
    (h1 : mat A.transpose (clockWeightedPower h y 1)=clockWeightedPolynomial h y L) :
    (4:K) • mat A.transpose (diag y (quadraticShadow b y h))=
      diag y (diag y (quadraticShadow b y h))+
        clockWeightedPolynomial h y (quadraticCorrection P L) := by
  rw [shadow_power_sum,map_add,smul_add,b3,h1]
  ext i
  simp only [clockWeightedPower,clockWeightedPolynomial,clockWeightedRow,diag_apply,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,quadraticCorrection,eval_sub,eval_add,eval_smul,smul_eq_mul,eval_pow,eval_X,pow_one]
  ring

variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- The actual affine h-advance multiplier cannot vanish when the
second and first reverse exterior donors are both h-active and
their true numerical clocks are distinct. Only the literal two
donors are used for the calibration, and full original strict
triangularity is used for the final zero-clock propagation. -/
theorem actual_sharp_affine_pivot_live
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (Q : SharpPaidRetraction A b) {cut : Fin 18} (C : SharpRetainedCut Q.kept cut)
    (other : quadraticSeed A b (sharpSixEmbed C 3)≠0)
    (diff : reflectedClock A (sharpSixEmbed C 3)≠reflectedClock A (sharpSixEmbed C 4)) :
    let e := sharpSixEmbed C
    let M := physicalSliceMatrix e Q.reduced
    let y := readPhysical e (reflectedClock A)
    let h := readPhysical e (quadraticSeed A b)
    ∃ L : K[X],L.degree<(2:WithBot ℕ) ∧ L≠0 ∧
      L.eval (y 4)=0 ∧ mat M.transpose h=clockWeightedPolynomial h y L := by
  dsimp only
  let e := sharpSixEmbed C
  let M := physicalSliceMatrix e Q.reduced
  let Y := reflectedClock A
  let H := quadraticSeed A b
  let y := readPhysical e Y
  let h := readPhysical e H
  let w := readPhysical e b
  obtain ⟨L,deg,root,oldH,slotH⟩ :=
    actual_sharp_restrict_newton_h strict ho f6 Q C 0 (by decide)
  have hW : clockWeightedPower H Y 0=H := by ext _; simp [clockWeightedPower,clockWeightedRow]
  have hw : clockWeightedPower h y 0=h := by ext _; simp [clockWeightedPower,clockWeightedRow]
  change mat A.transpose (clockWeightedPower H Y 0)=clockWeightedPolynomial H Y L at oldH
  change mat M.transpose (clockWeightedPower h y 0)=clockWeightedPolynomial h y L at slotH
  rw [hW] at oldH
  rw [hw] at slotH
  have protectedRows := actual_sharp_protected_successors_native strict ho f6
  obtain ⟨ep,et⟩ := actual_sharp_six_embed_protected protectedRows C
  have pen : y 4=Y penultimate18 := by change Y (e 4)=_;rw [ep]
  have liveH : h 4≠0 := by change H (e 4)≠0;rw [ep];exact protectedRows.penHLive
  have endH : h 5=0 := by change H (e 5)=0;rw [et];exact protectedRows.lastH
  have endY : y 5=0 := by
    change Y (e 5)=0
    rw [et]
    change (1:K)-nodes A (Fin.last 17)=0
    rw [protectedRows.lastUnit,sub_self]
  change ∃ L : K[X],L.degree<(2:WithBot ℕ) ∧ L≠0 ∧
      L.eval (y 4)=0 ∧ mat M.transpose h=clockWeightedPolynomial h y L
  refine ⟨L,deg,?_,by rw [pen];exact root,slotH⟩
  intro gone
  have zeroOld : mat A.transpose H=0 := by
    rw [oldH,gone]
    ext i
    simp [clockWeightedPolynomial,clockWeightedRow]
  have zeroSlot : mat M.transpose h=0 := by
    rw [slotH,gone]
    ext i
    simp [clockWeightedPolynomial,clockWeightedRow]
  obtain ⟨P₁,deg₁,root₁,_,slot₁⟩ :=
    actual_sharp_restrict_newton_b strict ho f6 Q C 1 (by decide) (by decide)
  obtain ⟨P₂,deg₂,root₂,old₂,slot₂⟩ :=
    actual_sharp_restrict_newton_b strict ho f6 Q C 2 (by decide) (by decide)
  obtain ⟨P₃,deg₃,root₃,old₃,slot₃⟩ :=
    actual_sharp_restrict_newton_b strict ho f6 Q C 3 (by decide) (by decide)
  obtain ⟨L₂,degL,rootL,oldL,slotL⟩ :=
    actual_sharp_restrict_newton_h strict ho f6 Q C 1 (by decide)
  let D := quadraticCorrection P₃ L₂
  have Ddeg : D.degree<(3:WithBot ℕ) := quadraticCorrection_degree deg₃ degL
  have hRoot : L₂.eval (Y penultimate18)=0 := rootL
  have bRoot : P₃.eval (Y penultimate18)=(Y penultimate18)^2 := root₃
  have Dpen : D.eval (Y penultimate18)=0 := by
    simp only [D,quadraticCorrection,eval_sub,eval_add,eval_smul,smul_eq_mul,eval_pow,eval_X,
      hRoot,bRoot,mul_zero,zero_add,sub_self]
  have calibrated₁ : P₁=1 := constant_eq_one_of_one_read deg₁ (by simpa using root₁)
  have B1 : (2:K)•mat M.transpose (fun i=>y i*w i)=quadraticShadow w y h := by
    change (2:K)•mat M.transpose (clockWeightedPower w y 1)=
      clockWeightedPower w y 2+clockWeightedPolynomial h y P₁ at slot₁
    rw [calibrated₁] at slot₁
    have bPow : clockWeightedPower w y 1=(fun i=>y i*w i) := by
      ext i
      simp only [clockWeightedPower,clockWeightedRow,pow_one]
    rw [bPow] at slot₁
    refine slot₁.trans ?_
    ext i
    simp only [clockWeightedPower,clockWeightedPolynomial,clockWeightedRow,quadraticShadow,
      Pi.add_apply,eval_one,one_mul]
    rw [add_comm]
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
    zeroSlot B1 P₂ D deg₂ (by rw [pen];exact pTwoAtPen) B2 Zslot
  have gEq : (3:K)•mat A.transpose (quadraticShadow b Y H)=diag Y (quadraticShadow b Y H) := by
    change (3:K)•mat A.transpose (H+clockWeightedPower b Y 2)=_
    rw [map_add,zeroOld,zero_add]
    change (3:K)•mat A.transpose (clockWeightedPower b Y 2)=_ at old₂
    rw [old₂,pTwo]
    ext i
    simp only [clockWeightedPower,clockWeightedPolynomial,clockWeightedRow,quadraticShadow,
      eval_X,diag_apply,Pi.add_apply]
    ring
  have penLive : Y penultimate18≠0 := by
    intro zero
    exact protectedRows.penOffUnit (sub_eq_zero.mp zero).symm
  have hMoment : (∑ i,Y i*H i)=0 := by
    have test := actual_sharp_hY_payment strict ho f6 0 (by decide) (one_mem_treeSpace A 0)
    rw [row_apply,dotProduct] at test
    simp only [diag_apply,Pi.one_apply,mul_one,one_mul] at test
    simpa only [Y,H,mul_comm] using test
  have bMoment : (∑ i,Y i^3*b i)≠0 := by
    have pay := reflected_power_mass ho 3 (by decide)
    intro zero
    have equ : reflectedProbe A b 0 3 1=∑ i,Y i^3*b i := by
      simp only [reflectedProbe,row_apply,dotProduct,Pi.one_apply,mul_one,pow_zero,one_mul,Y,mul_comm]
    rw [equ,zero,mul_zero] at pay
    exact one_ne_zero pay.symm
  exact raw_original_affine_zero_impossible strict b Y H D Ddeg aLive penLive
    (by rwa [←pen]) nearRoot Dpen gEq Zold hMoment bMoment

#print axioms quadratic_shadow_correction_eq
#print axioms actual_sharp_affine_pivot_live

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
