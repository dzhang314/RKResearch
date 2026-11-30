/- Arithmetic-only CRT receipts; do not import the rooted-tree proof. -/
module

@[expose] public section

namespace DIRK12BooleSeventeenPrimeCRTPortable

def modulus : Nat := 14583127
def defect : Nat := 3228965
def inverse : Nat := 11376936

theorem modulus_split : modulus = 13*17*19*23*151 := by decide +kernel
theorem residue_defects :
    [13,17,19,23,151].map (fun p : Nat => defect % p) = [12,2,10,18,132] := by
  decide +kernel
theorem product_inverse : (defect*inverse)%modulus=1 := by decide +kernel
theorem localization_factorization :
    (5039374016687003004211200:Nat) = (2^12*3^14*5^2*7^3*11^2)*(modulus*17) := by
  decide +kernel
#print axioms modulus_split
#print axioms residue_defects
#print axioms product_inverse
#print axioms localization_factorization
end DIRK12BooleSeventeenPrimeCRTPortable
