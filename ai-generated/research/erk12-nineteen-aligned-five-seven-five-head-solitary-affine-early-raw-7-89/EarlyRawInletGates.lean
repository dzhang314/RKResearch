module
public import Init

@[expose] public section

namespace ERK12.AffineEarlyRawInlet

def coeff (f : List Int) (i : Nat) : Int := f[i]?.getD 0
-- In X/t, all three coefficient lists are cleared by 15.
def k4 : List Int := [0,0,-60,60,-15]
def h5 : List Int := [0,0,0,-20,15,-3]
def r0 : List Int := [0,0,105,-115,30]

theorem correctedIdentityModel :
    (List.range 6).all (fun i =>
      4 * coeff r0 i == 5 * coeff h5 i - 7 * coeff k4 i -
        coeff (0 :: k4) i) = true := by decide

end ERK12.AffineEarlyRawInlet
