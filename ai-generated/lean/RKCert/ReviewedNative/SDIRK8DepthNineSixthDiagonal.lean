module

public import Init

@[expose] public section
namespace RKCert.Portable.SDIRK8DepthNineSixthDiagonal

def unit0 : Bool := ((0x2bcd1fb16aa * 0x212da9711d8 + 0x3e1 * 0x56bc7622487505002 + 1008 : Nat) == 1009 * 0x1760cbc68d164f0d142)
def unit1 : Bool := ((0x7ddfc2d64df * 0x42a5d45e9da + 0x39e * 0x56bc765dcce4f9756 + 1012 : Nat) == 1013 * 0x84d0948411f43dc3b76)

def factorSums (ds : List Nat) : Nat :=
  ds.foldl (fun b d => b ||| (b <<< d)) 1

def allowed : Nat :=
  factorSums [2, 2, 2, 3, 3, 9, 9, 20, 24, 32, 215, 215] &&&
  factorSums [4, 4, 4, 24, 24, 134, 171, 171] &&&
  factorSums [1, 1, 2, 2, 11, 11, 26, 482] &&&
  factorSums [1, 1, 2, 2, 4, 4, 4, 6, 6, 76, 76, 102, 252] &&&
  factorSums [3, 3, 30, 94, 203, 203]

theorem strictDiagonalReceipts : (unit0 && unit1 && (allowed == 1 + (1 <<< 536))) = true := by decide

end RKCert.Portable.SDIRK8DepthNineSixthDiagonal

#print axioms RKCert.Portable.SDIRK8DepthNineSixthDiagonal.strictDiagonalReceipts
