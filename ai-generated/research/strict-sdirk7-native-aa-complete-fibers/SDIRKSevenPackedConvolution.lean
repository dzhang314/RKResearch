module
public import Init

@[expose] public section
namespace RKResearch.PackedConvolution

/-- Ascending coefficients, evaluated as base-B integer digits. -/
def pack (B : Nat) (a : List Nat) : Nat := a.foldr (fun v t=>v+B*t) 0

def digits (B : Nat) : Nat→Nat→List Nat
  | 0,_ => []
  | n+1,x => x%B::digits B n (x/B)

def carryBase : Nat := 4294967296

/-- Conv with an entirely explicit no-carry test. The sum of all exact
nonnegative product coefficients is (sum a)(sum b). -/
def packedProdCheck (a b : List Nat) : Bool := decide (a.sum*b.sum<carryBase)

def packedProd (a b : List Nat) : List Nat :=
  digits carryBase (a.length+b.length) (pack carryBase a*pack carryBase b)

def packedMod101 (a b : List Nat) : List Nat := (packedProd a b).map (·%101)

end RKResearch.PackedConvolution
end
