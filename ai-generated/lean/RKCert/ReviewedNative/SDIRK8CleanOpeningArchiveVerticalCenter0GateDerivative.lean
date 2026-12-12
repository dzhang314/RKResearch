module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0CubicLift
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2FirstCongruence

@[expose] public section

/-! The exact oriented residue raw-gate derivative at a point on
the literal center-zero cubic. This only reads the derivative; it
does not use a gate equation at the original moving V. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Model
open Polynomial NormalizedTable
open VerticalCenter2Cross (baseOpening)
open VerticalCenter2Model (rawGatePoly orientedBase oriented_opening_read)
open IntegerPolyRootReplay.QuadraticAffine

private theorem map_center_zero_zp_read {R S : Type*} [CommRing R] [CommRing S] (f : R→+*S)
    (p : IntegerPolyRootReplay.ZP) (x : R) :
    f (IntegerPolyRootReplay.eval p x)=IntegerPolyRootReplay.eval p (f x) := by
  induction p with
  | nil=>simp [IntegerPolyRootReplay.eval]
  | cons a b ih=>simp only [IntegerPolyRootReplay.eval,map_intCast,map_add,map_mul,ih]

private theorem map_center_zero_sem_read {R S : Type*} [CommRing R] [CommRing S]
    (f : R→+*S) (g : Base→+*R) (x : R) (p : QL) :
    f (semRead g x p)=semRead (f.comp g) (f x) p := by
  simp only [semRead,map_add,map_mul,map_center_zero_zp_read,RingHom.comp_apply]

theorem oriented_raw_gate_center_zero_derivative {R : Type*} [CommRing R]
    (f : PointField→+*R) (x : R) (root : centerZeroCubic (559:R) x=0) :
    (rawGatePoly (559:R) (0:R)).derivative.eval x=
      (1001:R)*x^6*((centerZeroPoly (559:R)).derivative.eval x*
        semRead (f.comp orientedBase) x actualH0) := by
  let e : Base→+*R := f.comp orientedBase
  let c : R→+*R[X] := C
  let H : R[X] := semRead (c.comp e) X actualH0
  have scale : (2:R)^46*7^3=(1001:R) := by
    have q : (2:PointField)^46*7^3=1001 := by decide
    simpa only [map_mul,map_pow,map_ofNat] using congrArg f q
  have scaleP : (2:R[X])^46*7^3=C (1001:R) := by
    simpa only [map_mul,map_pow,map_ofNat,c] using congrArg c scale
  have opening : (c.comp e) baseOpening=C (559:R) := by
    change C (e baseOpening)=C (559:R)
    rw [show e baseOpening=(559:R) from oriented_opening_read f]
  have fact : rawGatePoly (559:R) (0:R)=C (1001:R)*X^6*(centerZeroPoly (559:R)*H) := by
    have p:=raw_gate_center_zero_factor (c.comp e) (X:R[X])
    rw [opening,scaleP,←center_zero_poly_literal (559:R)] at p
    simpa only [rawGatePoly,C_0,H] using p
  have evalHom : (evalRingHom x).comp (c.comp e)=e := by
    apply RingHom.ext
    intro t
    exact Polynomial.eval_C
  have hr : H.eval x=semRead e x actualH0 := by
    have read := map_center_zero_sem_read (evalRingHom x) (c.comp e) (X:R[X]) actualH0
    simpa only [Polynomial.coe_evalRingHom,Polynomial.eval_X,evalHom,H] using read
  rw [fact,derivative_mul,derivative_mul (f:=centerZeroPoly (559:R)) (g:=H)]
  simp only [Polynomial.eval_add,Polynomial.eval_mul,center_zero_poly_eval,root,zero_mul,mul_zero,
    zero_add,add_zero,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,hr,e]

theorem raw_gate_center_zero_simple {R : Type*} [CommRing R] [IsDomain R] (f : PointField→+*R)
    (x : R) (ng : x≠0) (root : centerZeroCubic (559:R) x=0)
    (live : semRead (f.comp orientedBase) x actualH0≠0) :
    (rawGatePoly (559:R) (0:R)).derivative.eval x≠0 := by
  have u : IsUnit (1001:PointField) := isUnit_iff_exists_inv.mpr ⟨378,by decide⟩
  have unit : (1001:R)≠0 := by simpa only [map_ofNat] using (u.map f).ne_zero
  rw [oriented_raw_gate_center_zero_derivative f x root]
  exact mul_ne_zero (mul_ne_zero unit (pow_ne_zero 6 ng))
    (mul_ne_zero (center_zero_cubic_simple f x root) live)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Model
