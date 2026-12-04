module

public import RKCert.ReviewedNative.SDIRK8SingleVerticalLocalSquare
import Mathlib.Tactic.FinCases

@[expose] public section

/-! The local square matrix uses no field operations. This second,
literally polynomial definition is suitable for reduction into a quotient
ring with zero divisors. -/
namespace RKResearch.Certified.Graded.FiveCoordinate.Local
open scoped Matrix
variable {K : Type*} [CommRing K]

def ringMatrix (g : K) (N : Matrix (Fin 5) (Fin 5) K) (c : Fin 5→K) : Matrix (Fin 5) (Fin 5) K :=
  let full (v : Fin 5→K):=N*ᵥv+g • v
  let mark (v : Fin 5→K):=c*v
  let one : Fin 5→K:=1
  let inp : Fin 4→Fin 5→K:=![one,mark one,mark (mark one),N*ᵥ(N*ᵥone)]
  let comm (v : Fin 5→K):=mark (full v)-full (mark v)-full (full v)
  let D:=(2:K) • full (mark one)-mark (mark one)
  Matrix.of (fun i j=>Fin.lastCases ((D i)^2) (fun k=>comm (inp k) i) j)

theorem ring_agrees {F : Type*} [Field F] (g : F) (N : Matrix (Fin 5) (Fin 5) F) (c : Fin 5→F) :
    localMatrix g N c=ringMatrix g N c:=by
  ext i j
  refine Fin.lastCases ?_ (fun k=>?_) j
  · simp only [localMatrix,rawMatrix,ringMatrix,Matrix.of_apply,Fin.lastCases_last,Pi.one_apply,div_one]
    rfl
  · simp only [localMatrix,rawMatrix,ringMatrix,Matrix.of_apply,Fin.lastCases_castSucc,Pi.one_apply,div_one]
    fin_cases k <;> rfl

end RKResearch.Certified.Graded.FiveCoordinate.Local
