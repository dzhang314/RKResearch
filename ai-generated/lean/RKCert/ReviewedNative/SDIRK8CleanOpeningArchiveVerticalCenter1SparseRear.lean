module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveSparseIntegerWedgeRead
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! Literal center-one rear kernels and the corresponding actual
normalized column reads. The three ordinary cofactors reuse the
stock signed circuit. There is no coefficient evaluation or lift. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
open SmallProjectiveCubicCut ArchiveQ0 ArchiveQ0.ExteriorPencil
open ArchiveQ0.ExteriorPencil.NormalizedColumns ArchiveIntegerWedge
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

variable {R : Type*} [CommRing R]

def e12 : Kernels R := view ![0,1,0,0] ![0,0,1,0]

def oneRearJCore (g : R) : Kernels R := view ![-g^3,0,0,1] ![0,g,-1,0]

theorem W_center_one (g : R) : W g (1:R)=scaleKernel (-(4:R)*g^2) e12 := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [W,view,ArchiveQ0.wedge,e12,rearHop,rearHead,a0,a1,a2,scaleKernel] <;> ring

theorem J_center_one (g : R) : J g (1:R)=scaleKernel (4:R) (oneRearJCore g) := by
  have q : reducedClock g (1:R)=(![0,g,-1,0]:Vectors R) := by
    funext i
    fin_cases i <;> simp [reducedClock] <;> ring
  have h (i : Fin 4) : baseHop g i=
      (![-g^3,0,0,1]:Vectors R) i+(3*g)*(![0,g,-1,0]:Vectors R) i := by
    fin_cases i <;> simp [baseHop]; ring
  funext i j
  simp only [J,oneRearJCore,scaleKernel,view,ArchiveQ0.wedge,q,h]
  ring

theorem W_one_supported (g : R) : HasUpperSupport (W g (1:R)) (some (1,2)) := by
  rw [W_center_one]
  intro m
  simp [ArchiveQ0.ExteriorPencil.contract,e12,view,ArchiveQ0.wedge,scaleKernel]

def centerOneColumnExpr (u : ℤ) (i : Fin 4) : Segre.Col Expr :=
  columnExpr u 1 none (some (1,2)) i

theorem actual_center_one_column_expr (g : R) (u : ℤ) (i : Fin 4) :
    readColumn g (centerOneColumnExpr u i)=normalized g (u:R) 1 i := by
  simpa only [centerOneColumnExpr,Int.cast_one] using
    read_column_expr g u 1 none (some (1,2)) trivial
      (by simpa only [Int.cast_one] using W_one_supported g) i

def rawCenterOneExpr (u : ℤ) (i : Fin 3) : Expr :=
  firstThreeExpr u 1 none (some (1,2)) i

theorem actual_raw_center_one_read (g : R) (u : ℤ) (i : Fin 3) :
    archiveRawNormalizedR g (u:R) 1 i.castSucc=Packing.read g (rawCenterOneExpr u i) := by
  simpa only [rawCenterOneExpr,Int.cast_one] using
    (read_first_three g u 1 none (some (1,2)) trivial
      (by simpa only [Int.cast_one] using W_one_supported g) i).symm

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
