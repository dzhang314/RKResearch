module
public import SDIRKSevenAACubicNormProgram

@[expose] public section
namespace RKResearch.Certified.MixedResidue.TowerVector

variable {A : Type u} [Arithmetic A]

/-- The negative lower coefficients of the normalized literal degree
d+1 polynomial, with no solver or inverse in the evaluator. -/
def normalizedVec {d : Nat} (a : Fin (d+2)→A) (iInv : A) : Vec A d :=
  ⟨List.ofFn (fun i : Fin (d+1)=>-(iInv*a i.castSucc)),by simp⟩

end RKResearch.Certified.MixedResidue.TowerVector
end
