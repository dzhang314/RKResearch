module
public import SDIRKSevenAAQuarticProjectionProgram
public import SDIRKSevenAAPrimaryIdentity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open RKResearch.Certified.CoefficientResultant
open scoped Matrix BigOperators

noncomputable section

section Generic
variable {A B : Type*} [Arithmetic A] [Arithmetic B]

attribute [local simp] ProgramMap.add ProgramMap.mul ProgramMap.neg

theorem quarticDet_map (h : ProgramMap A B) (p q : Fin 5→A) :
    h.f (quarticDet p q)=quarticDet (fun i=>h.f (p i)) (fun i=>h.f (q i)) := by
  simp [quarticDet,quarticMinor3,quarticBezoutCore,quarticWedge]

end Generic

variable {R : Type*} [CommRing R]
local instance : Arithmetic R := ringArith R

def quarticBezoutMat (p q : Fin 5→R) : Matrix (Fin 4) (Fin 4) R :=
  quarticBezoutCore p q

theorem quarticDet_ring (p q : Fin 5→R) :
    quarticDet p q=(quarticBezoutMat p q).det := by
  let m := quarticBezoutMat p q
  change quarticDet p q=m.det
  have e0 : m.submatrix Fin.succ (0:Fin 4).succAbove =
      !![m 1 1,m 1 2,m 1 3;
      m 2 1,m 2 2,m 2 3;
      m 3 1,m 3 2,m 3 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have e1 : m.submatrix Fin.succ (1:Fin 4).succAbove =
      !![m 1 0,m 1 2,m 1 3;
      m 2 0,m 2 2,m 2 3;
      m 3 0,m 3 2,m 3 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have e2 : m.submatrix Fin.succ (2:Fin 4).succAbove =
      !![m 1 0,m 1 1,m 1 3;
      m 2 0,m 2 1,m 2 3;
      m 3 0,m 3 1,m 3 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have e3 : m.submatrix Fin.succ (3:Fin 4).succAbove =
      !![m 1 0,m 1 1,m 1 2;
      m 2 0,m 2 1,m 2 2;
      m 3 0,m 3 1,m 3 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change quarticDet p q=
    (-1:R)^0*m 0 0*(m.submatrix Fin.succ (0:Fin 4).succAbove).det+
    ((-1:R)^1*m 0 1*(m.submatrix Fin.succ (1:Fin 4).succAbove).det+
    ((-1:R)^2*m 0 2*(m.submatrix Fin.succ (2:Fin 4).succAbove).det+
    ((-1:R)^3*m 0 3*(m.submatrix Fin.succ (3:Fin 4).succAbove).det+0)))
  rw [e0,e1,e2,e3]
  norm_num [quarticDet,quarticMinor3,Matrix.det_fin_three,quarticBezoutMat,m,subR]
  ring

lemma evalCoeffs_quartic (p : Fin 5→R) (x : R) :
    evalCoeffs p x=p 0+p 1*x+p 2*x^2+p 3*x^3+p 4*x^4 := by
  norm_num [evalCoeffs,Fin.sum_univ_succ,Fin.sum_univ_zero]
  ring

/-- The fixed quartic Bézout determinant detects actual roots even
if either literal top coefficient drops. No polynomial division is
part of this implication. -/
theorem quarticDet_zero_of_root (p q : Fin 5→R) (x : R)
    (hp : evalCoeffs p x=0) (hq : evalCoeffs q x=0) : quarticDet p q=0 := by
  rw [evalCoeffs_quartic] at hp hq
  let y : Fin 4→R := ![1,x,x^2,x^3]
  let b := quarticBezoutMat p q
  let f := b *ᵥ y
  have h3 : f 3=0 := by
    norm_num [f,b,y,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Fin.sum_univ_zero,
      quarticBezoutMat,quarticBezoutCore,quarticWedge,subR]
    linear_combination p 4*hq-q 4*hp
  have h2 : f 2-x*f 3=0 := by
    norm_num [f,b,y,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Fin.sum_univ_zero,
      quarticBezoutMat,quarticBezoutCore,quarticWedge,subR]
    linear_combination p 3*hq-q 3*hp
  have h1 : f 1-x*f 2=0 := by
    norm_num [f,b,y,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Fin.sum_univ_zero,
      quarticBezoutMat,quarticBezoutCore,quarticWedge,subR]
    linear_combination p 2*hq-q 2*hp
  have h0 : f 0-x*f 1=0 := by
    norm_num [f,b,y,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Fin.sum_univ_zero,
      quarticBezoutMat,quarticBezoutCore,quarticWedge,subR]
    linear_combination p 1*hq-q 1*hp
  rw [h3,mul_zero,sub_zero] at h2
  rw [h2,mul_zero,sub_zero] at h1
  rw [h1,mul_zero,sub_zero] at h0
  have ker : f=0 := by funext i; fin_cases i; exacts [h0,h1,h2,h3]
  rw [quarticDet_ring]
  exact det_zero_of_kernel_coordinate_one b y 0 rfl ker

theorem excTapeShift_read (v z : R) (n : Nat) (p : BivCoeff) :
    coeffBiv v z (List.replicate n [] ++ p)=z^n*coeffBiv v z p := by
  induction n with
  | zero => simp
  | succ n h =>
    rw [List.replicate_succ,List.cons_append]
    change (0:R)+z*coeffBiv v z (List.replicate n []++p)=_
    rw [h,zero_add]
    ring

local instance : Arithmetic BivCoeff := bivArith

/-- Multiplicative pseudo-reduction preserves every literal common
root, regardless of whether the quartic leader is invertible. -/
theorem excPseudoStep_preserves (v z : R) (q r : BivCoeff) (j : Nat)
    (hQ : coeffBiv v z q=0) (hR : coeffBiv v z r=0) :
    coeffBiv v z (excPseudoStep q r j)=0 := by
  let g := coeffBivMap v z
  change g.f ([excCol q 4]*r ⊖ (List.replicate (j-4) []++([excCol r j]*q)))=0
  rw [g.sub,g.mul]
  rw [show g.f r=0 from hR,
    show g.f (List.replicate (j-4) []++([excCol r j]*q))=z^(j-4)*g.f ([excCol r j]*q) from
      excTapeShift_read v z _ _,
    g.mul,show g.f q=0 from hQ,mul_zero,mul_zero,mul_zero]
  simp [subR]

theorem excPseudoReduce_preserves (v z : R) (q r : BivCoeff) (n : Nat)
    (hQ : coeffBiv v z q=0) (hR : coeffBiv v z r=0) :
    coeffBiv v z (excPseudoReduce q r n)=0 := by
  induction n generalizing r with
  | zero => exact hR
  | succ n h =>
    exact h _ (excPseudoStep_preserves v z q r _ hQ hR)

#print axioms quarticDet_zero_of_root
#print axioms excPseudoReduce_preserves

end
end RKResearch.Certified.MixedResidue.AAFour
end
