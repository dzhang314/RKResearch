module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1CubicLift
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1FactorChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2FirstCongruence

@[expose] public section

/-! The literal raw-gate slope at the oriented center-one residue.
The simple cubic derivative alone does not pay this slope:
the exact gate factor also retains the live diagonal and H1. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model
open Polynomial NormalizedTable
open VerticalCenter2Cross (baseOpening)
open VerticalCenter2Model (rawGatePoly orientedBase oriented_opening_read)
open IntegerPolyRootReplay.QuadraticAffine

private theorem map_center_one_zp_read {R S : Type*} [CommRing R] [CommRing S] (f : R→+*S)
    (p : IntegerPolyRootReplay.ZP) (x : R) :
    f (IntegerPolyRootReplay.eval p x)=IntegerPolyRootReplay.eval p (f x) := by
  induction p with
  | nil=>simp [IntegerPolyRootReplay.eval]
  | cons a b ih=>simp only [IntegerPolyRootReplay.eval,map_intCast,map_add,map_mul,ih]

private theorem map_center_one_sem_read {R S : Type*} [CommRing R] [CommRing S]
    (f : R→+*S) (g : Base→+*R) (x : R) (p : QL) :
    f (semRead g x p)=semRead (f.comp g) (f x) p := by
  simp only [semRead,map_add,map_mul,map_center_one_zp_read,RingHom.comp_apply]

theorem oriented_raw_gate_center_one_derivative {R : Type*} [CommRing R]
    (f : PointField→+*R) (x : R) (root : centerOneCubic (559:R) x=0) :
    (rawGatePoly (559:R) (1:R)).derivative.eval x=
      (2:R)^46*7^3*x^6*((centerOnePoly (559:R)).derivative.eval x*
        semRead (f.comp orientedBase) x actualH1) := by
  let e : Base→+*R := f.comp orientedBase
  let c : R→+*R[X] := C
  let H : R[X] := semRead (c.comp e) X actualH1
  have scaleP : (2:R[X])^46*7^3=C ((2:R)^46*7^3) := by
    simp only [map_mul,map_pow,map_ofNat]
  have opening : (c.comp e) baseOpening=C (559:R) := by
    change C (e baseOpening)=C (559:R)
    rw [show e baseOpening=(559:R) from oriented_opening_read f]
  have cone : C (1:R)=(1:R[X]) := map_one C
  have fact : rawGatePoly (559:R) (1:R)=C ((2:R)^46*7^3)*X^6*(centerOnePoly (559:R)*H) := by
    have p:=raw_gate_center_one_factor (c.comp e) (X:R[X])
    rw [opening,scaleP,←center_one_poly_literal (559:R)] at p
    simpa only [rawGatePoly,cone,H] using p
  have evalHom : (evalRingHom x).comp (c.comp e)=e := by
    apply RingHom.ext
    intro t
    exact Polynomial.eval_C
  have hr : H.eval x=semRead e x actualH1 := by
    have read:=map_center_one_sem_read (evalRingHom x) (c.comp e) (X:R[X]) actualH1
    simpa only [Polynomial.coe_evalRingHom,Polynomial.eval_X,evalHom,H] using read
  rw [fact,derivative_mul,derivative_mul (f:=centerOnePoly (559:R)) (g:=H)]
  simp only [Polynomial.eval_add,Polynomial.eval_mul,center_one_poly_eval,root,zero_mul,mul_zero,
    zero_add,add_zero,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,hr,e]

theorem raw_gate_center_one_simple {R : Type*} [CommRing R] [IsDomain R] (f : PointField→+*R)
    (x : R) (ng : x≠0) (root : centerOneCubic (559:R) x=0)
    (live : semRead (f.comp orientedBase) x actualH1≠0) :
    (rawGatePoly (559:R) (1:R)).derivative.eval x≠0 := by
  have u2 : IsUnit (2:PointField) := isUnit_iff_exists_inv.mpr ⟨516,by decide⟩
  have u7 : IsUnit (7:PointField) := isUnit_iff_exists_inv.mpr ⟨442,by decide⟩
  have n2 : (2:R)≠0 := by simpa only [map_ofNat] using (u2.map f).ne_zero
  have n7 : (7:R)≠0 := by simpa only [map_ofNat] using (u7.map f).ne_zero
  rw [oriented_raw_gate_center_one_derivative f x root]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 46 n2) (pow_ne_zero 3 n7))
    (pow_ne_zero 6 ng)) (mul_ne_zero (center_one_cubic_simple f x root) live)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model
