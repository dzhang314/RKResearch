module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticQ012Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section

/-! Four literal calibrated columns at zero diagonal. Each
calculation uses only its original two selected rows and
columns, with the stock strict, mass-polar, and clock-polar
entries in that order. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open SmallProjectiveCubicCut ArchiveQ0
open ArchiveQ0.ExteriorPencil
open ArchiveQ0.ExteriorPencil.ConstantColumns (e23)
open ArchiveQ0.FrontSlot (wordBasis)
open IntegralWord (affine mass)

variable {R : Type*} [CommRing R]

def quadraticUnitVector (i : Fin 4) : Vectors R := fun j=>if j=i then 1 else 0

def quadraticPairKernel (i j : Fin 4) : Kernels R :=
  view (quadraticUnitVector i) (quadraticUnitVector j)

theorem quadratic_pair_kernel_E23 : quadraticPairKernel (R:=R) 2 3=e23 := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [quadraticPairKernel,quadraticUnitVector,e23,
      ConstantColumns.basisTwo,ConstantColumns.basisThree,view,wedge]

theorem quadratic_pair_kernel_E13 : quadraticPairKernel (R:=R) 1 3=quadraticCrossE13 := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [quadraticPairKernel,quadraticUnitVector,quadraticCrossE13,view,wedge]

private theorem quadratic_contract_simple (M : Kernels R) (i j : Fin 4) (h : i.val<j.val) :
    contract (fun a b=>quadraticPairKernel i j a b*M a b)=M i j := by
  fin_cases i <;> fin_cases j <;>
    simp_all [contract,quadraticPairKernel,quadraticUnitVector,view,wedge]

def quadraticPairMinor (M : Kernels R) (i j k l : Fin 4) : R :=
  M i k*M j l-M i l*M j k

private theorem quadratic_exterior_simple (M : Kernels R) (i j k l : Fin 4)
    (hij : i.val<j.val) (hkl : k.val<l.val) :
    exteriorValue M (quadraticPairKernel i j) (quadraticPairKernel k l)=
      quadraticPairMinor M i j k l := by
  calc
    _=pairPush M (quadraticPairKernel k l) i j := quadratic_contract_simple _ i j hij
    _=contract (fun a b=>quadraticPairKernel k l a b*wedge (M i) (M j) a b) := by
      unfold pairPush
      congr 1
      funext a b
      exact mul_comm _ _
    _=_ := quadratic_contract_simple _ k l hkl

theorem quadratic_Y_zero_simple (i j k l : Fin 4) (hij : i.val<j.val) (hkl : k.val<l.val) :
    Y (0:R) (quadraticPairKernel i j) (quadraticPairKernel k l)=
      let T := wordBasis (0:R) [none]
      let M := wordBasis (0:R) []
      let C := wordBasis (0:R) [some 0]
      (⟨quadraticPairMinor T i j k l,
        quadraticPairMinor (addKernel M T) i j k l-quadraticPairMinor M i j k l-quadraticPairMinor T i j k l,
        quadraticPairMinor (addKernel C T) i j k l-quadraticPairMinor C i j k l-quadraticPairMinor T i j k l⟩ :
          Segre.Col R) := by
  simp only [Y,exteriorPolar,quadratic_exterior_simple _ i j k l hij hkl]

theorem quadratic_Y_E23_E23 : Y (0:R) e23 e23=⟨-8,-112,-56⟩ := by
  rw [←quadratic_pair_kernel_E23,quadratic_Y_zero_simple 2 3 2 3 (by decide) (by decide)]
  norm_num [quadraticPairMinor,addKernel,wordBasis,affine,readTerminal,basisMoment,mass,Nat.factorial]

theorem quadratic_Y_E23_E13 : Y (0:R) e23 quadraticCrossE13=⟨-112,-1456,-784⟩ := by
  rw [←quadratic_pair_kernel_E23,←quadratic_pair_kernel_E13,
    quadratic_Y_zero_simple 2 3 1 3 (by decide) (by decide)]
  norm_num [quadraticPairMinor,addKernel,wordBasis,affine,readTerminal,basisMoment,mass,Nat.factorial]

theorem quadratic_Y_E13_E23 : Y (0:R) quadraticCrossE13 e23=⟨-112,-1456,-672⟩ := by
  rw [←quadratic_pair_kernel_E23,←quadratic_pair_kernel_E13,
    quadratic_Y_zero_simple 1 3 2 3 (by decide) (by decide)]
  norm_num [quadraticPairMinor,addKernel,wordBasis,affine,readTerminal,basisMoment,mass,Nat.factorial]

theorem quadratic_Y_E23_E03 : Y (0:R) e23 (quadraticPairKernel 0 3)=⟨-1008,-12096,-7056⟩ := by
  rw [←quadratic_pair_kernel_E23,quadratic_Y_zero_simple 2 3 0 3 (by decide) (by decide)]
  norm_num [quadraticPairMinor,addKernel,wordBasis,affine,readTerminal,basisMoment,mass,Nat.factorial]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
