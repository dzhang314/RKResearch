module

public import Init

@[expose] public section
namespace RKCert.Portable.SDIRK8DepthNineEqualScaleOne

def nodal (u x : Int) : Bool :=
  let b := 1+2*u-u^2
  let k := 4*u-b*(2-u)
  let j := 4*u^3-12*u^2+3*u+2
  let h := 2*u^2*k
  let d0 := k*(1+u)*(1+2*u)-2*k*b*(1+2*u)-b*j*(1+u)
  let d1 := -k*(2+3*u)+2*k*b*(2+2*u)+b*j*(2+u)
  let d2 := k-2*k*b-b*j
  let t := d0+d1*x+d2*x^2
  let v := 6*h*(x-1)-3*b*d1-2*d2*(b-1+(b+1)*x)
  let n := b*(6*d0*x+3*d1*x^2+2*d2*x^3-6*t)
  t*v-h*n == 16*u^7*(u-1)^2*(u-2)*(x-1)*(x-1-u)*(x-1-2*u)

def row (u : Int) : Nat → Bool
  | 0 => true
  | n+1 => nodal u (Int.ofNat n) && row u n

def grid : Nat → Bool
  | 0 => true
  | n+1 => row (Int.ofNat n) 5 && grid n

theorem originalCubicGrid : grid 20 = true := by decide

end RKCert.Portable.SDIRK8DepthNineEqualScaleOne

#print axioms RKCert.Portable.SDIRK8DepthNineEqualScaleOne.originalCubicGrid
