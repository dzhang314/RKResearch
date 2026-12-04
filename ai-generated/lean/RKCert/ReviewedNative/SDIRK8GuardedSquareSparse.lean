module

public import RKCert.ReviewedNative.SDIRK8GuardedSquareCode
import Mathlib.Tactic.FinCases

@[expose] public section
namespace RKResearch.Certified.Graded.GuardedSquare
open scoped Matrix
variable {R : Type*} [CommRing R]

def sparseApply (u : Fin 13→R) (v : Fin 5→R) : Fin 5→R :=
  ![0,u 1*v 0,u 5*v 0+u 4*v 1,u 6*v 0+(u 7*v 1+u 8*v 2),
    u 9*v 0+(u 10*v 1+(u 11*v 2+u 12*v 3))]

theorem strict_apply (u : Fin 13→R) (v : Fin 5→R) : (strict u)*ᵥv=sparseApply u v:=by
  funext i
  fin_cases i <;> simp [strict,sparseApply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]

def sparseFull (u : Fin 13→R) (v : Fin 5→R) : Fin 5→R:=sparseApply u v+u 0 • v
def sparseMark (u : Fin 13→R) (v : Fin 5→R) : Fin 5→R:=clocks u*v
def sparseComm (u : Fin 13→R) (v : Fin 5→R) : Fin 5→R :=
  sparseMark u (sparseFull u v)-sparseFull u (sparseMark u v)-sparseFull u (sparseFull u v)
def sparseDefect (u : Fin 13→R) : Fin 5→R :=
  (2:R) • sparseFull u (sparseMark u 1)-sparseMark u (sparseMark u 1)
def sparseSquare (u : Fin 13→R) : Matrix (Fin 5) (Fin 5) R :=
  let v : Fin 4→Fin 5→R:=![1,sparseMark u 1,sparseMark u (sparseMark u 1),sparseApply u (sparseApply u 1)]
  Matrix.of (fun i j=>Fin.lastCases ((sparseDefect u i)^2) (fun k=>sparseComm u (v k) i) j)

theorem ring_sparse (u : Fin 13→R) :
    FiveCoordinate.Local.ringMatrix (u 0) (strict u) (clocks u)=sparseSquare u:=by
  simp only [FiveCoordinate.Local.ringMatrix,sparseSquare,sparseDefect,sparseComm,sparseFull,sparseMark,strict_apply]

end RKResearch.Certified.Graded.GuardedSquare
