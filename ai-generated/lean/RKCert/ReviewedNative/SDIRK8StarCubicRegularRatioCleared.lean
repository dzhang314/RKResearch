module

public import Init

/-! Cleared scalar kernels for the true ratio-normalized terminal derivative and the scaled actual grade-four row.
It does not assume that the ratio is a unit at a residue place. -/

@[expose] public section
namespace RKCert.Portable.SDIRK8StarCubicRegularRatioCleared

theorem trueRatioTerminalDerivativeCleared
    (z k sx sc vx vc dc dx : Int)
    (hz : z ≠ 0)
    (hx : vx = z*sx) (hc : k*vc = 2*z*sc)
    (h : k*vx*dc = 2*vc*dx) :
    k*k*sx*dc = 4*sc*dx := by
  have w := congrArg (fun q : Int => k*q) h
  have wl : k * (k*vx*dc) = z*(k*k*sx*dc) := by rw [hx]; ac_rfl
  have wr : k * (2*vc*dx) = 2*(k*vc)*dx := by ac_rfl
  have wrr : 2*(2*z*sc)*dx = z*(4*sc*dx) := by
    calc
      2*(2*z*sc)*dx = (2*2)*z*sc*dx := by ac_rfl
      _ = z*(4*sc*dx) := by change 4*z*sc*dx = z*(4*sc*dx); ac_rfl
  rw [wl, wr, hc, wrr] at w
  have hzero : z*((k*k*sx*dc)-(4*sc*dx))=0 := by
    rw [Int.mul_sub, w]
    omega
  exact Int.sub_eq_zero.mp ((Int.mul_eq_zero.mp hzero).resolve_left hz)


theorem scaleActualGradeFourReadsCleared
    (t h ell L d Y ah tau : Int)
    (ht : t*h = 1)
    (ha : d*(ah-h) = ell-L*h)
    (hq : d*(tau-2*Y*h) = ell-L*h) :
    d*(t*ah) = d+t*ell-L ∧
    d*(t*tau) = 2*Y*d+t*ell-L := by
  have eda : t*(d*ah) = d*(t*ah) := by ac_rfl
  have edt : t*(d*tau) = d*(t*tau) := by ac_rfl
  have e0 : t*(d*h) = d := by
    calc
      t*(d*h) = d*(t*h) := by ac_rfl
      _ = d := by simp [ht]
  have e1 : t*(L*h) = L := by
    calc
      t*(L*h) = L*(t*h) := by ac_rfl
      _ = L := by simp [ht]
  have e2 : t*(d*(2*Y*h)) = 2*Y*d := by
    calc
      t*(d*(2*Y*h)) = (2*Y*d)*(t*h) := by ac_rfl
      _ = 2*Y*d := by simp [ht]
  have fa := congrArg (fun v : Int => t*v) ha
  have fq := congrArg (fun v : Int => t*v) hq
  change t*(d*(ah-h)) = t*(ell-L*h) at fa
  change t*(d*(tau-2*Y*h)) = t*(ell-L*h) at fq
  simp only [Int.mul_sub] at fa fq
  rw [eda, e0, e1] at fa
  rw [edt, e2, e1] at fq
  exact ⟨by omega, by omega⟩

#print axioms trueRatioTerminalDerivativeCleared
#print axioms scaleActualGradeFourReadsCleared
end RKCert.Portable.SDIRK8StarCubicRegularRatioCleared
