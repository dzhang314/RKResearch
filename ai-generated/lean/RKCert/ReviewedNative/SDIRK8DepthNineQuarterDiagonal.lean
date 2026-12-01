module

public import Init

@[expose] public section
namespace RKCert.Portable.SDIRK8DepthNineQuarterDiagonal

def unit0 : Bool := ((0x8b371fb575543f91d7f8a701e78f4f4cc63f214eb68bc08d2ea612f604319fdd1cbee563b6627abf87bee9c03095e9 * 0x39b71ee2980edf5da77aa43e4e1035dd4d9dc48cee4e6952e734bd88bb957a1059700468184125082cb671ad077127 + 0xaee087b8577175a439d5cb3c8d69fc26c6d0b4871bb6ce40b1ff243cd623322abfe9eb739d98c609dd820 * 0x63236b7cf7eff4af4b90bc1c6b279ba5b091ae7534487404027c24860366646f3d4cada67c16c7a7fa7b4530d84539202dda + 1008 : Nat) == 1009 * 0x7f7a664c48b7396999d7b02a965b77a330b83ec495b0555246053ec38690ee2f1fa4d66b5bdc9c7a0f191bf226a11ed906f8bdefcf9f57c33370ff5e9ec5717b8f83009b9530165de4eb5387597de799d91003d3a61dd2d8fd6c1ac9f)
def unit1 : Bool := ((0x27e * 0xd0 + 0x0 * 0x2540be467 + 1012 : Nat) == 1013 * 0x84)

def factorSums (ds : List Nat) : Nat :=
  ds.foldl (fun b d => b ||| (b <<< d)) 1

def allowed : Nat :=
  factorSums [12, 12, 12, 14, 14, 18, 78, 190, 190] &&&
  factorSums [1, 1, 2, 2, 4, 24, 25, 25, 34, 43, 43, 43, 43, 250] &&&
  factorSums [1, 1, 7, 7, 52, 70, 134, 268] &&&
  factorSums [1, 1, 2, 4, 4, 7, 7, 7, 7, 152, 152, 196] &&&
  factorSums [1, 1, 2, 2, 8, 17, 17, 74, 209, 209] &&&
  factorSums [12, 12, 38, 38, 220, 220] &&&
  factorSums [2, 2, 5, 5, 88, 438]

theorem strictDiagonalReceipts : (unit0 && unit1 && (allowed == 1 + (1 <<< 540))) = true := by decide

end RKCert.Portable.SDIRK8DepthNineQuarterDiagonal

#print axioms RKCert.Portable.SDIRK8DepthNineQuarterDiagonal.strictDiagonalReceipts
