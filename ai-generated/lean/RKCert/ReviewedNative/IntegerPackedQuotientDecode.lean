module

public import RKCert.ReviewedNative.IntegerPolyPacking

@[expose] public section

/-! A quotient polynomial need not be shipped as a separate list of giant
integers. Recover a candidate from a signed radix expansion of the integer
quotient, then validate both original packing checks. Nothing about the
decoding algorithm, integrality, or rounding is a soundness assumption. -/
namespace RKResearch.Certified.IntegerPolyRootReplay.Packing

def signedDigits (B : Nat) : Nat → Int → ZP
  | 0, _ => []
  | k+1, value =>
    let a := (value + (B/2 : Nat)) % (B : Int) - (B/2 : Nat)
    a :: signedDigits B k ((value-a)/(B:Int))

def decodedQuotient (B slots : Nat) (e : Expr) (modulus : ZP) : ZP :=
  signedDigits B slots (read (B:Int) e / eval modulus (B:Int))

def decodedCheck (B slots : Nat) (e : Expr) (modulus : ZP) : Bool :=
  let q := decodedQuotient B slots e modulus
  decide (read (B:Int) e = eval modulus (B:Int) * eval q (B:Int)) &&
    decide (bound e + norm modulus * norm q < B)

theorem read_eq_zero_of_decoded {K : Type*} [CommRing K] (x : K)
    {B slots : Nat} {e : Expr} {modulus : ZP}
    (root : eval modulus x=0) (checked : decodedCheck B slots e modulus = true) :
    read x e = 0 := by
  have h := Bool.and_eq_true_iff.mp checked
  exact quotient_from_packed x root (of_decide_eq_true h.1) (of_decide_eq_true h.2)

end RKResearch.Certified.IntegerPolyRootReplay.Packing
