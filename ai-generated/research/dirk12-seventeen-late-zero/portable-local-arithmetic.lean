module

public import Init

@[expose] public section

namespace DIRK12LateZeroPortable

def originalDen : Nat := 5039374016687003004211200
def lateDen : Nat := 305807018854790483872181066130341843227387048188860965113227892651768838898370130289730196180785553599791721930486639649759737965925430833940328649622200000000000

theorem denominator_gcd : Nat.gcd originalDen lateDen = 83650923417600 * 13 * 17 * 23 := by decide

theorem smooth_divides_factorial_cube : (479001600 : Nat)^3 % 83650923417600 = 0 := by decide

theorem next_bush_mixed_bezout :
    (125639985 : Int) * 1122346847 + 209528698 * (-672994403) = 1 := by decide

end DIRK12LateZeroPortable

#print axioms DIRK12LateZeroPortable.denominator_gcd
#print axioms DIRK12LateZeroPortable.smooth_divides_factorial_cube
#print axioms DIRK12LateZeroPortable.next_bush_mixed_bezout
