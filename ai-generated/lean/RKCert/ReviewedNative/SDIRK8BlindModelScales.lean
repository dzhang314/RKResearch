module

public import RKCert.ReviewedNative.SDIRK8BlindProductFile
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.BlindProducts.Models
variable {K : Type*} [Field K]

def fC0 (g _x : K) : K := (40320+(g*((-2257920)+(g*(47416320+(g*((-474163200)+(g*(2370816000+(g*((-5689958400)+(g*(5689958400+(g*(-1625702400)))))))))))))))

set_option maxHeartbeats 2000000 in
theorem eqC0 (g x : K) : coeff0 g=fC0 g x := by
  norm_num [fC0,coeff0,coeff1,scalar,flow,affine,mass,Nat.factorial,run3,run4,from2]
  ring

def fC1 (g x : K) : K := ((120960+(x*(-322560)))+(g*(((-5160960)+(x*13547520))+(g*((79027200+(x*(-203212800)))+(g*(((-541900800)+(x*1354752000))+(g*((1693440000+(x*(-4064256000)))+(g*(((-2167603200)+(x*4877107200))+(g*(812851200+(x*(-1625702400)))))))))))))))

set_option maxHeartbeats 2000000 in
theorem eqC1 (g x : K) : coeff1 g x=fC1 g x := by
  norm_num [fC1,coeff0,coeff1,scalar,flow,affine,mass,Nat.factorial,run3,run4,from2]
  ring

end RKResearch.Certified.Graded.IntegralWord.Delayed.BlindProducts.Models
