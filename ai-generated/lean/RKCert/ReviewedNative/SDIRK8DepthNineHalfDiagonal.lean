module

public import Init

@[expose] public section
namespace RKCert.Portable.SDIRK8DepthNineHalfDiagonal

def mask (xs : List Nat) : Nat := xs.foldl (fun acc n => acc ||| (acc <<< n)) 1

theorem onlyTrivialFactorDegrees : (mask [1,1,2,14,16,26,30,54] &&& mask [3,19,22,100] &&& mask [1,2,2,3,3,4,12,54,63] &&& mask [6,36,42,60]) = 1 + 2^144 := by decide

theorem bothTrueFourthNorms : (366^2 + 477 * 366 * 191 + 788 * 191^2) % 1009 = 107 ∧ (654^2 + 260 * 654 * 740 + 733 * 740^2) % 1019 = 745 := by decide

end RKCert.Portable.SDIRK8DepthNineHalfDiagonal

#print axioms RKCert.Portable.SDIRK8DepthNineHalfDiagonal.onlyTrivialFactorDegrees
#print axioms RKCert.Portable.SDIRK8DepthNineHalfDiagonal.bothTrueFourthNorms
