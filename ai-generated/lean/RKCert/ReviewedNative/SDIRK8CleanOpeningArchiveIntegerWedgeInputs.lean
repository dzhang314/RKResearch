module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNormalizedTableRead
public import RKCert.ReviewedNative.IntegerPolyPacking
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! Integer-clock wedge inputs for the normalized columns. Every
J/W coordinate is one monomial in the diagonal, and the three
actual word matrices are constant, affine, constant. No coefficient
table or ring of truncated germs is required. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.ArchiveIntegerWedge
open SmallProjectiveCubicCut GradedPathHeight.MiddlePencil IntegralWord
open ArchiveQ0 ArchiveQ0.FrontSlot ArchiveQ0.ExteriorPencil
open ArchiveQ0.ExteriorPencil.NormalizedColumns
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

def headKernel {R : Type*} [CommRing R] (right : Bool) (g u : R) : Kernels R :=
  if right then W g u else J g u

def slotDegree (i j : Fin 4) : ℕ := 5-i.val-j.val

variable {R S : Type*} [CommRing R] [CommRing S]

theorem head_kernel_grade (right : Bool) (g u : R) (i j : Fin 4) :
    headKernel right g u i j=g^(slotDegree i j)*headKernel right 1 u i j := by
  cases right <;> fin_cases i <;> fin_cases j <;>
    simp [headKernel,slotDegree,W,J,view,wedge,scaleKernel,baseHop,reducedClock,
      rearHop,rearHead,a0,a1,a2] <;> ring

private theorem head_kernel_map (f : R→+*S) (right : Bool) (g u : R) (i j : Fin 4) :
    f (headKernel right g u i j)=headKernel right (f g) (f u) i j := by
  cases right <;> fin_cases i <;> fin_cases j <;>
    simp [headKernel,W,J,view,wedge,scaleKernel,baseHop,reducedClock,
      rearHop,rearHead,a0,a1,a2,map_ofNat]

def headExpr (right : Bool) (u : ℤ) (i j : Fin 4) : Expr :=
  .atom (IntegerPolyRootReplay.shift [headKernel right (1:ℤ) u i j] (slotDegree i j))

theorem read_head_expr (g : R) (u : ℤ) (right : Bool) (i j : Fin 4) :
    Packing.read g (headExpr right u i j)=headKernel right g (u:R) i j := by
  have c : ((headKernel right (1:ℤ) u i j:ℤ):R)=headKernel right 1 (u:R) i j := by
    have z:=head_kernel_map (Int.castRingHom R) right (1:ℤ) u i j
    change ((headKernel right (1:ℤ) u i j:ℤ):R)=headKernel right ((1:ℤ):R) (u:R) i j at z
    simpa only [Int.cast_one] using z
  calc
    _=g^(slotDegree i j)*headKernel right 1 (u:R) i j := by
      simp only [headExpr,Packing.read,eval_shift,IntegerPolyRootReplay.eval,mul_zero,add_zero,c]
    _=_ := (head_kernel_grade right g (u:R) i j).symm

def wordKind {A : Type*} [Zero A] (b : Fin 3) : List (Option A) :=
  ![[],[none],[some 0]] b

def wordExpr (b : Fin 3) (i j : Fin 4) : Expr :=
  let a : ℤ := mass (i.val+j.val+1)
  let h : ℤ := mass (i.val+1+j.val+1)
  ![.atom [a],.atom [h,-a],.atom [((i.val+1:ℕ):ℤ)*h]] b

theorem read_word_expr (g : R) (b : Fin 3) (i j : Fin 4) :
    Packing.read g (wordExpr b i j)=wordBasis g (wordKind b) i j := by
  fin_cases b
  · change Packing.read g (.atom [(mass (i.val+j.val+1):ℤ)])=(mass (i.val+j.val+1):R)
    simp only [Packing.read,IntegerPolyRootReplay.eval,Int.cast_natCast,mul_zero,add_zero]
  · change Packing.read g (.atom [(mass (i.val+1+j.val+1):ℤ),-(mass (i.val+j.val+1):ℤ)])=
      (mass (i.val+1+j.val+1):R)-g*(mass (i.val+j.val+1):R)
    simp only [Packing.read,IntegerPolyRootReplay.eval,Int.cast_natCast,Int.cast_neg,mul_zero,add_zero]
    ring
  · change Packing.read g (.atom [((i.val+1:ℕ):ℤ)*(mass (i.val+1+j.val+1):ℤ)])=
      ((i.val+1:ℕ):R)*1*(mass (i.val+1+j.val+1):R)-0*(mass (i.val+j.val+1):R)
    simp only [Packing.read,IntegerPolyRootReplay.eval,Int.cast_mul,Int.cast_natCast,
      mul_zero,add_zero,mul_one,zero_mul,sub_zero]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.ArchiveIntegerWedge
