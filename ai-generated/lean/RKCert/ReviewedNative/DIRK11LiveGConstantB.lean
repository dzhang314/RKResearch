module

/-! Cleared polynomial, rank-one and adjacent commutator gates. -/@[expose] public section
namespace RKResearch.DIRK11LiveGConstantB
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Four true Jacobi moment columns. The stage parameter vector has the
literal product entry a*beta, not an independent fitted variable. -/
theorem pencil_columns (x a beta Q K : R) :
    (x-1)*(x-a)*(K-4*beta*Q) =
      4*(x-1)*Q*(a*beta)-(x-1)*K*a
         -4*x*(x-1)*Q*beta+x*(x-1)*K := by grind

/-- The signed cofactor vector at rank three necessarily satisfies the
same zero minor as (a*beta,a,beta,1). -/
theorem rank_one (a beta k v₀ v₁ v₂ v₃ : R)
    (h₀ : v₀=k*a*beta) (h₁ : v₁=k*a)
    (h₂ : v₂=k*beta) (h₃ : v₃=k) :
    v₀*v₃-v₁*v₂=0 := by rw [h₀,h₁,h₂,h₃]; grind

/-- Use the actual two support columns and the diagonal in K(XV),
unaffected by a zero entry of the adjacent ghost tap. -/
theorem adjacent_marked_commutator (a r da dr u t kb kr out : R)
    (kin : kb+kr-da^2*u=0)
    (adj : kr=(a-r-da-dr)*t)
    (read : out=kb+r*kr-a*da^2*u) :
    out=(1-a)*da^2*u+(r-1)*(a-r-da-dr)*t := by
  rw [read]
  calc
    _=(1-a)*da^2*u+(r-1)*kr+(kb+kr-da^2*u) := by grind
    _=(1-a)*da^2*u+(r-1)*kr := by rw [kin]; grind
    _=_ := by rw [adj]; grind

end RKResearch.DIRK11LiveGConstantB
#print axioms RKResearch.DIRK11LiveGConstantB.pencil_columns
#print axioms RKResearch.DIRK11LiveGConstantB.rank_one
#print axioms RKResearch.DIRK11LiveGConstantB.adjacent_marked_commutator
