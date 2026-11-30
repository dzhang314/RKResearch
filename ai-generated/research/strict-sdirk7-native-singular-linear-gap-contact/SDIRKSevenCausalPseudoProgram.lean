module
public import SDIRKSevenAAPrimaryCoeffProgram

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

section
variable {A : Type u} [Arithmetic A]

/-- Formal pseudo-division step on ascending coefficients. It uses a
fixed shift and coefficient, even when a specialized leading coefficient
is zero. -/
def causalPseudoStep (a b : List A) (n m : Nat) : List A :=
  let c := a[n]?.getD (numR 0)
  let d := b[m]?.getD (numR 0)
  addCoeffs (a.map (d*·))
    (List.replicate (n-m) (numR 0)++b.map (fun x=>-c*x))

def causalPseudoPath (a b : List A) (degrees : List Nat) (m : Nat) : List A :=
  degrees.foldl (fun r i=>causalPseudoStep r b i m) a

def causalFixedPseudoRemainder (a b : List A) (n m : Nat) : List A :=
  causalPseudoPath a b (List.range' m (n+1-m)).reverse m

end
end RKResearch.Certified.MixedResidue.AAFour
end
