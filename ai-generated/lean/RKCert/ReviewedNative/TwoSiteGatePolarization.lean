module

public import RKCert.ReviewedNative.TwoSiteQuadraticMomentGate
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.TwoSiteSquare
variable {R : Type*} [CommRing R]

private def form (v a b mx ux my uy dx vx dy vy t : R) :=
  v*(mx+t*ux)*(my+t*uy)+a*(dx+t*vx)*(my+t*uy)+b*(dy+t*vy)*(mx+t*ux)

private theorem polarized (v a b mx ux my uy dx vx dy vy t : R) :
    let f:=form v a b mx ux my uy dx vx dy vy
    2*f t=2*f 0+t*(f 1-f (-1))+t^2*(f 1+f (-1)-2*f 0) := by
  unfold form
  ring

/-- Exactly quadratic in the donor parameter, including all zero
coefficients; valid over every commutative ring without dividing by 2. -/
theorem gate_polarization (T : Jet R) (g x y t : R) :
    let f:=fun b=>gate T g b x y
    2*f t=2*f 0+t*(f 1-f (-1))+t^2*(f 1+f (-1)-2*f 0) := by
  let L:=x-y
  let a:=T.y1-y*T.y0
  let b:=x*T.y0-T.y1
  let v:=L^2*squareRead T g+4*L*(kappa g x*a+kappa g y*b)
  let mx:=markRead T g 0 y
  let my:=markRead T g 0 x
  let dx:=contact g 0 y x
  let dy:=contact g 0 x y
  let ux:=T.m 2-y*T.m 1
  let uy:=T.m 2-x*T.m 1
  let vx:=x*(x-y)
  let vy:=y*(y-x)
  have m (h t : R) : markRead T g t h=markRead T g 0 h+t*(T.m 2-h*T.m 1):=by unfold markRead;ring
  have c (h j t : R) : contact g t j h=contact g 0 j h+t*(h*(h-j)):=by unfold contact donor;ring
  have eq (t : R) : gate T g t x y=form v (4*a^2) (4*b^2) mx ux my uy dx vx dy vy t:=by
    unfold gate
    rw [m y t,m x t,c x y t,c y x t]
    rfl
  change 2*gate T g t x y=2*gate T g 0 x y+t*(gate T g 1 x y-gate T g (-1) x y)+
    t^2*(gate T g 1 x y+gate T g (-1) x y-2*gate T g 0 x y)
  simp only [eq]
  exact polarized _ _ _ _ _ _ _ _ _ _ _ _

end RKResearch.Certified.TwoSiteSquare
