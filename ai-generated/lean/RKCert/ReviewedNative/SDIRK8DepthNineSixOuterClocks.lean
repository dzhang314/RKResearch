module

public import Init

@[expose] public section
namespace RKCert.Portable.SDIRK8DepthNineSixOuterClocks

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2048

def mask (xs : List Nat) : Nat := xs.foldl (fun acc n => acc ||| (acc <<< n)) 1

theorem allFiveFactorDegreeCovers : (mask [2,18,96,151,158,265] &&& mask [1,7,12,19,20,95,536] &&& mask [6,8,38,212,426]) = 1 + 2^690 ∧ (mask [1,18,20,74,158,198,221] &&& mask [108,582]) = 1 + 2^690 ∧ (mask [1,1,10,12,30,67,95,176,231] &&& mask [1,4,5,9,27,59,183,335] &&& mask [1,1,1,3,5,17,96,208,291] &&& mask [33,105,170,315] &&& mask [16,42,43,56,115,161,190]) = 1 + 2^623 ∧ (mask [1,1,3,3,20,57,85,175,208,659] &&& mask [3,11,11,37,1150] &&& mask [1,5,5,26,40,177,958]) = 1 + 2^1212 ∧ (mask [10,21,66,120,407] &&& mask [2,2,4,5,35,41,150,184,201] &&& mask [3,6,14,176,190,235] &&& mask [1,1,1,2,4,14,93,508]) = 1 + 2^624 := by decide

theorem allTenTrueFourthNorms : (1^2 + 0 * 1 * 0 + 1012 * 0^2) % 1013 = 1 ∧ (353^2 + 0 * 353 * 0 + 1020 * 0^2) % 1021 = 47 ∧ (921^2 + 0 * 921 * 0 + 1008 * 0^2) % 1009 = 681 ∧ (468^2 + 0 * 468 * 0 + 1020 * 0^2) % 1021 = 530 ∧ (355^2 + 349 * 355 * 310 + 501 * 310^2) % 1009 = 421 ∧ (242^2 + 885 * 242 * 591 + 867 * 591^2) % 1013 = 337 ∧ (892^2 + 0 * 892 * 0 + 1008 * 0^2) % 1009 = 572 ∧ (181^2 + 0 * 181 * 0 + 1018 * 0^2) % 1019 = 153 ∧ (688^2 + 261 * 688 * 835 + 287 * 835^2) % 1031 = 943 ∧ (374^2 + 999 * 374 * 212 + 469 * 212^2) % 1033 = 97 := by decide

end RKCert.Portable.SDIRK8DepthNineSixOuterClocks

#print axioms RKCert.Portable.SDIRK8DepthNineSixOuterClocks.allFiveFactorDegreeCovers
#print axioms RKCert.Portable.SDIRK8DepthNineSixOuterClocks.allTenTrueFourthNorms
