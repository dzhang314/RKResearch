module

public import RKCert.ReviewedNative.DIRK13HermiteProbes
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

/-! The six literal low reverse rows of the real width-18 DIRK13
construction. Ordered real ingress of the selected algebraic root and
all nine reads on these actual rows are checked independently. -/
namespace RKResearch.Certified.Graded.DIRK13Hermite.NativePrefix

open scoped Matrix
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

abbrev Vec6 := Fin 6 → ℝ

def eqn (k : ℝ) : ℝ := 22702080000*k^2+44209625600*k+199463751

noncomputable def y : Vec6 := ![0,1,(7 / 5),1,(14 / 11),(-3 / 10)]
noncomputable def g : Vec6 := ![0,(1 / 6),0,(-1 / 6),0,0]
noncomputable def h (k : ℝ) : Vec6 := ![0,0,(343 / 1800),(5 / 12),(8575 / 43923),1 * k]

noncomputable def taps (k : ℝ) : Matrix (Fin 6) (Fin 6) ℝ := !![0,0,0,0,0,0;
  (1 / 2),(1 / 2),0,0,0,0;
  (28 / 75),(343 / 300),(-7 / 60),0,0,0;
  (11 / 42),(5 / 3),(-25 / 42),(-1 / 3),0,0;
  (1498 / 3993),(100499 / 87846),(-875 / 3993),(-2401 / 87846),0,0;
  (-754071 / 3920000) + (-1471 / 3675) * k,(72921 / 2080000) + (2371 / 1950) * k,(162423 / 2665600) + (-5459 / 833) * k,(72921 / 2080000) + (-9329 / 1950) * k,(-78490401 / 678160000) + (6427399 / 635775) * k,(-117513 / 955825) + (47296 / 114699) * k]

noncomputable def P (x : ℝ) : ℝ := ((-272 / 125)) + ((16 / 125)) * x
noncomputable def Q (x : ℝ) : ℝ := ((-329 / 180)) + ((11 / 9)) * x
noncomputable def C (k x : ℝ) : ℝ := ((-128061684685626 / 21183604422175) + (-31258716432384 / 46603929728785) * k) + ((2219036597244076 / 529590110554375) + (15629358216192 / 9320785945757) * k) * x + ((-65235732091078 / 21183604422175) + (-64431231830016 / 46603929728785) * k) * x^2 + ((18039059310316 / 21183604422175) + (318966494208 / 847344176887) * k) * x^3
noncomputable def R (k x : ℝ) : ℝ := ((-115273511956043 / 76260975919830) + (-5207524188160 / 27962357837271) * k) + ((202525384930187 / 381304879599150) + (13018810470400 / 27962357837271) * k) * x + ((2706749457977 / 16946883537740) + (-10733876387840 / 27962357837271) * k) * x^2 + ((180085151895 / 1694688353774) + (265690009600 / 2542032530661) * k) * x^3

theorem taps_lower (k : ℝ) : (taps k).IsLowerTriangular := by
  intro i j hij
  change i<j at hij
  fin_cases i <;> fin_cases j <;> norm_num [taps] at *

theorem read_one (k : ℝ) :
    mat (taps k) ((1 : Vec6)) = (y) := by
  ext i
  fin_cases i
  · simp [mat_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,taps,y,g,h,P,Q,C,R,
      Pi.pow_apply,Pi.smul_apply,Pi.mul_apply,Pi.add_apply,smul_eq_mul] <;> ring
  · simp [mat_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,taps,y,g,h,P,Q,C,R,
      Pi.pow_apply,Pi.smul_apply,Pi.mul_apply,Pi.add_apply,smul_eq_mul] <;> ring
  · simp [mat_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,taps,y,g,h,P,Q,C,R,
      Pi.pow_apply,Pi.smul_apply,Pi.mul_apply,Pi.add_apply,smul_eq_mul] <;> ring
  · simp [mat_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,taps,y,g,h,P,Q,C,R,
      Pi.pow_apply,Pi.smul_apply,Pi.mul_apply,Pi.add_apply,smul_eq_mul] <;> ring
  · simp [mat_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,taps,y,g,h,P,Q,C,R,
      Pi.pow_apply,Pi.smul_apply,Pi.mul_apply,Pi.add_apply,smul_eq_mul] <;> ring
  · simp [mat_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,taps,y,g,h,P,Q,C,R,
      Pi.pow_apply,Pi.smul_apply,Pi.mul_apply,Pi.add_apply,smul_eq_mul] <;> ring

theorem read_clock (k : ℝ) :
    mat (taps k) (y) = (fun i => y i^2/2) := by
  ext i
  fin_cases i
  · simp [mat_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,taps,y,g,h,P,Q,C,R,
      Pi.pow_apply,Pi.smul_apply,Pi.mul_apply,Pi.add_apply,smul_eq_mul] <;> ring
  · simp [mat_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,taps,y,g,h,P,Q,C,R,
      Pi.pow_apply,Pi.smul_apply,Pi.mul_apply,Pi.add_apply,smul_eq_mul] <;> ring
  · simp [mat_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,taps,y,g,h,P,Q,C,R,
      Pi.pow_apply,Pi.smul_apply,Pi.mul_apply,Pi.add_apply,smul_eq_mul] <;> ring
  · simp [mat_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,taps,y,g,h,P,Q,C,R,
      Pi.pow_apply,Pi.smul_apply,Pi.mul_apply,Pi.add_apply,smul_eq_mul] <;> ring
  · simp [mat_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,taps,y,g,h,P,Q,C,R,
      Pi.pow_apply,Pi.smul_apply,Pi.mul_apply,Pi.add_apply,smul_eq_mul] <;> ring
  · simp [mat_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,taps,y,g,h,P,Q,C,R,
      Pi.pow_apply,Pi.smul_apply,Pi.mul_apply,Pi.add_apply,smul_eq_mul] <;> ring

theorem read_clock2 (k : ℝ) :
    mat (taps k) (y^2) = (fun i => y i^3/3+g i) := by
  ext i
  fin_cases i
  · simp [mat_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,taps,y,g,h,P,Q,C,R,
      Pi.pow_apply,Pi.smul_apply,Pi.mul_apply,Pi.add_apply,smul_eq_mul] <;> ring
  · simp [mat_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,taps,y,g,h,P,Q,C,R,
      Pi.pow_apply,Pi.smul_apply,Pi.mul_apply,Pi.add_apply,smul_eq_mul] <;> ring
  · simp [mat_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,taps,y,g,h,P,Q,C,R,
      Pi.pow_apply,Pi.smul_apply,Pi.mul_apply,Pi.add_apply,smul_eq_mul] <;> ring
  · simp [mat_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,taps,y,g,h,P,Q,C,R,
      Pi.pow_apply,Pi.smul_apply,Pi.mul_apply,Pi.add_apply,smul_eq_mul] <;> ring
  · simp [mat_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,taps,y,g,h,P,Q,C,R,
      Pi.pow_apply,Pi.smul_apply,Pi.mul_apply,Pi.add_apply,smul_eq_mul] <;> ring
  · simp [mat_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,taps,y,g,h,P,Q,C,R,
      Pi.pow_apply,Pi.smul_apply,Pi.mul_apply,Pi.add_apply,smul_eq_mul] <;> ring

theorem read_clock3 (k : ℝ) :
    mat (taps k) (y^3) = (fun i => y i^4/4+3*g i/2+(-18 / 25)*h k i) := by
  ext i
  fin_cases i
  · simp [mat_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,taps,y,g,h,P,Q,C,R,
      Pi.pow_apply,Pi.smul_apply,Pi.mul_apply,Pi.add_apply,smul_eq_mul] <;> ring
  · simp [mat_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,taps,y,g,h,P,Q,C,R,
      Pi.pow_apply,Pi.smul_apply,Pi.mul_apply,Pi.add_apply,smul_eq_mul] <;> ring
  · simp [mat_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,taps,y,g,h,P,Q,C,R,
      Pi.pow_apply,Pi.smul_apply,Pi.mul_apply,Pi.add_apply,smul_eq_mul] <;> ring
  · simp [mat_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,taps,y,g,h,P,Q,C,R,
      Pi.pow_apply,Pi.smul_apply,Pi.mul_apply,Pi.add_apply,smul_eq_mul] <;> ring
  · simp [mat_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,taps,y,g,h,P,Q,C,R,
      Pi.pow_apply,Pi.smul_apply,Pi.mul_apply,Pi.add_apply,smul_eq_mul] <;> ring
  · simp [mat_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,taps,y,g,h,P,Q,C,R,
      Pi.pow_apply,Pi.smul_apply,Pi.mul_apply,Pi.add_apply,smul_eq_mul] <;> ring

theorem read_clock4 (k : ℝ) :
    mat (taps k) (y^4) = (fun i => y i^5/5+9*g i/5+h k i*P (y i)) := by
  ext i
  fin_cases i
  · simp [mat_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,taps,y,g,h,P,Q,C,R,
      Pi.pow_apply,Pi.smul_apply,Pi.mul_apply,Pi.add_apply,smul_eq_mul] <;> ring
  · simp [mat_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,taps,y,g,h,P,Q,C,R,
      Pi.pow_apply,Pi.smul_apply,Pi.mul_apply,Pi.add_apply,smul_eq_mul] <;> ring
  · simp [mat_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,taps,y,g,h,P,Q,C,R,
      Pi.pow_apply,Pi.smul_apply,Pi.mul_apply,Pi.add_apply,smul_eq_mul] <;> ring
  · simp [mat_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,taps,y,g,h,P,Q,C,R,
      Pi.pow_apply,Pi.smul_apply,Pi.mul_apply,Pi.add_apply,smul_eq_mul] <;> ring
  · simp [mat_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,taps,y,g,h,P,Q,C,R,
      Pi.pow_apply,Pi.smul_apply,Pi.mul_apply,Pi.add_apply,smul_eq_mul] <;> ring
  · simp [mat_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,taps,y,g,h,P,Q,C,R,
      Pi.pow_apply,Pi.smul_apply,Pi.mul_apply,Pi.add_apply,smul_eq_mul] <;> ring

theorem read_clock5 (k : ℝ) (hk : eqn k=0) :
    mat (taps k) (y^5) = (fun i => y i^6/6+2*g i+h k i*C k (y i)) := by
  unfold eqn at hk
  ext i
  fin_cases i
  · simp [mat_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,taps,y,g,h,P,Q,C,R,
      Pi.pow_apply,Pi.smul_apply,Pi.mul_apply,Pi.add_apply,smul_eq_mul] <;> ring
  · simp [mat_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,taps,y,g,h,P,Q,C,R,
      Pi.pow_apply,Pi.smul_apply,Pi.mul_apply,Pi.add_apply,smul_eq_mul] <;> ring
  · simp [mat_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,taps,y,g,h,P,Q,C,R,
      Pi.pow_apply,Pi.smul_apply,Pi.mul_apply,Pi.add_apply,smul_eq_mul] <;> ring
  · simp [mat_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,taps,y,g,h,P,Q,C,R,
      Pi.pow_apply,Pi.smul_apply,Pi.mul_apply,Pi.add_apply,smul_eq_mul] <;> ring
  · simp [mat_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,taps,y,g,h,P,Q,C,R,
      Pi.pow_apply,Pi.smul_apply,Pi.mul_apply,Pi.add_apply,smul_eq_mul] <;> ring
  · simp [mat_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,taps,y,g,h,P,Q,C,R,
      Pi.pow_apply,Pi.smul_apply,Pi.mul_apply,Pi.add_apply,smul_eq_mul] <;> linear_combination (140501 / 2437890290000000) * hk

theorem read_head (k : ℝ) :
    mat (taps k) (g) = (fun i => g i/2+h k i) := by
  ext i
  fin_cases i
  · simp [mat_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,taps,y,g,h,P,Q,C,R,
      Pi.pow_apply,Pi.smul_apply,Pi.mul_apply,Pi.add_apply,smul_eq_mul] <;> ring
  · simp [mat_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,taps,y,g,h,P,Q,C,R,
      Pi.pow_apply,Pi.smul_apply,Pi.mul_apply,Pi.add_apply,smul_eq_mul] <;> ring
  · simp [mat_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,taps,y,g,h,P,Q,C,R,
      Pi.pow_apply,Pi.smul_apply,Pi.mul_apply,Pi.add_apply,smul_eq_mul] <;> ring
  · simp [mat_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,taps,y,g,h,P,Q,C,R,
      Pi.pow_apply,Pi.smul_apply,Pi.mul_apply,Pi.add_apply,smul_eq_mul] <;> ring
  · simp [mat_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,taps,y,g,h,P,Q,C,R,
      Pi.pow_apply,Pi.smul_apply,Pi.mul_apply,Pi.add_apply,smul_eq_mul] <;> ring
  · simp [mat_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,taps,y,g,h,P,Q,C,R,
      Pi.pow_apply,Pi.smul_apply,Pi.mul_apply,Pi.add_apply,smul_eq_mul] <;> ring

theorem read_spread (k : ℝ) (hk : eqn k=0) :
    mat (taps k) (h k) = (fun i => h k i*Q (y i)) := by
  unfold eqn at hk
  ext i
  fin_cases i
  · simp [mat_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,taps,y,g,h,P,Q,C,R,
      Pi.pow_apply,Pi.smul_apply,Pi.mul_apply,Pi.add_apply,smul_eq_mul] <;> ring
  · simp [mat_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,taps,y,g,h,P,Q,C,R,
      Pi.pow_apply,Pi.smul_apply,Pi.mul_apply,Pi.add_apply,smul_eq_mul] <;> ring
  · simp [mat_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,taps,y,g,h,P,Q,C,R,
      Pi.pow_apply,Pi.smul_apply,Pi.mul_apply,Pi.add_apply,smul_eq_mul] <;> ring
  · simp [mat_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,taps,y,g,h,P,Q,C,R,
      Pi.pow_apply,Pi.smul_apply,Pi.mul_apply,Pi.add_apply,smul_eq_mul] <;> ring
  · simp [mat_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,taps,y,g,h,P,Q,C,R,
      Pi.pow_apply,Pi.smul_apply,Pi.mul_apply,Pi.add_apply,smul_eq_mul] <;> ring
  · simp [mat_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,taps,y,g,h,P,Q,C,R,
      Pi.pow_apply,Pi.smul_apply,Pi.mul_apply,Pi.add_apply,smul_eq_mul] <;> linear_combination (1 / 55055520000) * hk

theorem read_clockSpread (k : ℝ) (hk : eqn k=0) :
    mat (taps k) (y*h k) = (fun i => h k i*R k (y i)) := by
  unfold eqn at hk
  ext i
  fin_cases i
  · simp [mat_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,taps,y,g,h,P,Q,C,R,
      Pi.pow_apply,Pi.smul_apply,Pi.mul_apply,Pi.add_apply,smul_eq_mul] <;> ring
  · simp [mat_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,taps,y,g,h,P,Q,C,R,
      Pi.pow_apply,Pi.smul_apply,Pi.mul_apply,Pi.add_apply,smul_eq_mul] <;> ring
  · simp [mat_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,taps,y,g,h,P,Q,C,R,
      Pi.pow_apply,Pi.smul_apply,Pi.mul_apply,Pi.add_apply,smul_eq_mul] <;> ring
  · simp [mat_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,taps,y,g,h,P,Q,C,R,
      Pi.pow_apply,Pi.smul_apply,Pi.mul_apply,Pi.add_apply,smul_eq_mul] <;> ring
  · simp [mat_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,taps,y,g,h,P,Q,C,R,
      Pi.pow_apply,Pi.smul_apply,Pi.mul_apply,Pi.add_apply,smul_eq_mul] <;> ring
  · simp [mat_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,taps,y,g,h,P,Q,C,R,
      Pi.pow_apply,Pi.smul_apply,Pi.mul_apply,Pi.add_apply,smul_eq_mul] <;> linear_combination (1416409921 / 134219317618900800000) * hk

noncomputable def discriminant : ℝ := 44209625600^2-4*22702080000*199463751
noncomputable def zHead : ℝ := (-44209625600-Real.sqrt discriminant)/(2*22702080000)

theorem threshold : 0 < discriminant := by norm_num [discriminant]

theorem zHead_eqn : eqn zHead=0 := by
  have sq := Real.sq_sqrt (le_of_lt threshold)
  unfold eqn zHead
  unfold discriminant at sq ⊢
  linear_combination (1/90808320000:ℝ) * sq

theorem zHead_box : (-1.9428601:ℝ)<zHead ∧ zHead<(-1.9428597:ℝ) := by
  have lo : (44004295558:ℝ) < Real.sqrt discriminant :=
    (Real.lt_sqrt (by norm_num)).2 (by norm_num [discriminant])
  have hi : Real.sqrt discriminant < (44004295559:ℝ) :=
    (Real.sqrt_lt' (by norm_num)).2 (by norm_num [discriminant])
  unfold zHead
  constructor <;> linarith

theorem zHead_tight : (-1.942859887:ℝ)<zHead ∧ zHead<(-1.942859886:ℝ) := by
  have lo : (44004295558:ℝ) < Real.sqrt discriminant :=
    (Real.lt_sqrt (by norm_num)).2 (by norm_num [discriminant])
  have hi : Real.sqrt discriminant < (44004295559:ℝ) :=
    (Real.sqrt_lt' (by norm_num)).2 (by norm_num [discriminant])
  unfold zHead
  constructor <;> linarith

noncomputable def qa (k : ℝ) : ℝ :=
  (639723378496/104129066587)*k + 19331042761861/15619359988050
noncomputable def qb (k : ℝ) : ℝ :=
  -589862855667/371889523525 - (100172076672/14875580941)*k
noncomputable def vDisc (k : ℝ) : ℝ := qa k^2-4*qb k
noncomputable def vHead : ℝ := (-qa zHead-Real.sqrt (vDisc zHead))/2

theorem qa_bounds : (-10.698446735:ℝ)<qa zHead ∧ qa zHead<(-10.698446728:ℝ) := by
  obtain ⟨lo,hi⟩ := zHead_tight
  unfold qa
  constructor <;> linarith

theorem qb_bounds : (11.497083435:ℝ)<qb zHead ∧ qb zHead<(11.497083443:ℝ) := by
  obtain ⟨lo,hi⟩ := zHead_tight
  unfold qb
  constructor <;> linarith

theorem vDisc_bounds : (8.27456515:ℝ)^2 < vDisc zHead ∧ vDisc zHead < (8.27456520:ℝ)^2 := by
  obtain ⟨lo,hi⟩ := qa_bounds
  obtain ⟨loB,hiB⟩ := qb_bounds
  have a : 0 < -qa zHead := by linarith
  have ha : (-qa zHead-(10.698446728:ℝ))*(-qa zHead+10.698446728)>0 :=
    mul_pos (by linarith) (by linarith)
  have hb : ((10.698446735:ℝ)+qa zHead)*(10.698446735-qa zHead)>0 :=
    mul_pos (by linarith) (by linarith)
  unfold vDisc
  constructor <;> nlinarith

theorem vDisc_pos : 0 < vDisc zHead := lt_trans (by norm_num) vDisc_bounds.1

theorem vHead_eqn : vHead^2+qa zHead*vHead+qb zHead=0 := by
  have h := Real.sq_sqrt (le_of_lt vDisc_pos)
  unfold vHead
  unfold vDisc at h ⊢
  linear_combination (1/4:ℝ)*h

theorem vHead_box : (1.21194076:ℝ)<vHead ∧ vHead<(1.21194080:ℝ) := by
  obtain ⟨al,au⟩ := qa_bounds
  have low : (8.27456515:ℝ)<Real.sqrt (vDisc zHead) :=
    (Real.lt_sqrt (by norm_num)).2 vDisc_bounds.1
  have high : Real.sqrt (vDisc zHead)<(8.27456520:ℝ) :=
    (Real.sqrt_lt' (by norm_num)).2 vDisc_bounds.2
  unfold vHead
  constructor <;> linarith

end RKResearch.Certified.Graded.DIRK13Hermite.NativePrefix

#print axioms RKResearch.Certified.Graded.DIRK13Hermite.NativePrefix.read_spread
#print axioms RKResearch.Certified.Graded.DIRK13Hermite.NativePrefix.read_clockSpread
#print axioms RKResearch.Certified.Graded.DIRK13Hermite.NativePrefix.zHead_eqn
#print axioms RKResearch.Certified.Graded.DIRK13Hermite.NativePrefix.vHead_eqn
#print axioms RKResearch.Certified.Graded.DIRK13Hermite.NativePrefix.vHead_box
