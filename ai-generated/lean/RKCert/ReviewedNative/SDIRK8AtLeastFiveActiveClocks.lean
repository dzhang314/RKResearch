module

public import Init

@[expose] public section
namespace RKCert.Portable.SDIRK8AtLeastFiveActiveClocks

def gaussianAt (x : Nat) : Bool :=
  (70*x^4 + 90*x^2 + 1) % 103 == (140*x^3 + 20*x) % 103

def roots : List Nat := [7,30,74,97]

def admissiblePair (g x : Nat) : Bool :=
  g == x || (!roots.contains ((4*g+103-x)%103) &&
             !roots.contains ((2*x+103-g)%103) &&
             (List.range 103).all (fun v =>
                g*(1+v)%103 != x || (4*v^2+v)%103 != (v^3+2)%103))

theorem GaussianReverseHead :
    (List.range 103).filter gaussianAt = roots ∧
    roots.all (fun g => roots.all (admissiblePair g)) = true := by decide

end RKCert.Portable.SDIRK8AtLeastFiveActiveClocks
#print axioms RKCert.Portable.SDIRK8AtLeastFiveActiveClocks.GaussianReverseHead
