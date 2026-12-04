module

public import RKCert.ReviewedNative.SDIRK8GuardedSquareSparse

@[expose] public section
namespace RKResearch.Certified.Graded.GuardedSquare
variable {R : Type*} [CommRing R]

@[simp] theorem full_coord (u : Fin 13→R) (v : Fin 5→R) (i : Fin 5) :
    sparseFull u v i=sparseApply u v i+u 0*v i:=rfl
@[simp] theorem mark_coord (u : Fin 13→R) (v : Fin 5→R) (i : Fin 5) :
    sparseMark u v i=clocks u i*v i:=rfl
@[simp] theorem comm_coord (u : Fin 13→R) (v : Fin 5→R) (i : Fin 5) :
    sparseComm u v i=clocks u i*sparseFull u v i-sparseFull u (sparseMark u v) i-sparseFull u (sparseFull u v) i:=rfl
@[simp] theorem defect_coord (u : Fin 13→R) (i : Fin 5) :
    sparseDefect u i=2*sparseFull u (sparseMark u 1) i-sparseMark u (sparseMark u 1) i:=rfl

@[simp] theorem strict_coord0 (u : Fin 13→R) (v : Fin 5→R) : sparseApply u v 0=0:=rfl
@[simp] theorem strict_coord1 (u : Fin 13→R) (v : Fin 5→R) : sparseApply u v 1=u 1*v 0:=rfl
@[simp] theorem strict_coord2 (u : Fin 13→R) (v : Fin 5→R) : sparseApply u v 2=u 5*v 0+u 4*v 1:=rfl
@[simp] theorem strict_coord3 (u : Fin 13→R) (v : Fin 5→R) : sparseApply u v 3=u 6*v 0+(u 7*v 1+u 8*v 2):=rfl
@[simp] theorem strict_coord4 (u : Fin 13→R) (v : Fin 5→R) :
    sparseApply u v 4=u 9*v 0+(u 10*v 1+(u 11*v 2+u 12*v 3)):=rfl

@[simp] theorem clock_coord0 (u : Fin 13→R) : clocks u 0=u 0:=rfl
@[simp] theorem clock_coord1 (u : Fin 13→R) : clocks u 1=u 0+u 1:=rfl
@[simp] theorem clock_coord2 (u : Fin 13→R) : clocks u 2=u 0+2*u 1:=rfl
@[simp] theorem clock_coord3 (u : Fin 13→R) : clocks u 3=u 2:=rfl
@[simp] theorem clock_coord4 (u : Fin 13→R) : clocks u 4=u 3:=rfl
end RKResearch.Certified.Graded.GuardedSquare
