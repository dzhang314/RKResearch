module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticClockCrossedFace
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3IncidenceFinalIntModel
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R2FactorTapes
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C0StrictChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C1StrictChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C2StrictChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C3StrictChecked
import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3PerturbedPrimitive
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticClockCrossedFace
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticClockConstant
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3IncidenceFinalIntModel
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3IncidencePowerWindow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! One conditional width-21 comparison for the actual W=0 clock
jet. A signed Laplace read eliminates the fourth normalized cofactor.
The literal strict tapes, opening tapes and affine/guard bank are
reused by reference. No comparison of their coefficients is made here. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open Polynomial SmallProjectiveCubicCut RegularClock RegularClock.KroneckerSource
open ArchiveQ0 (rearGuard cut)
open ArchiveQ0.ExteriorPencil (Y)
open ArchiveQ0.ExteriorPencil.NormalizedColumns (normalized)
open ArchiveQ0.ExteriorPencil.ConstantColumns
  (wScale e23 normalized_map normalized_at_zero)
open RKResearch.Certified.PolynomialFourColumnGuard (cofactors)
open RKResearch.Certified.PolynomialRankOneConstantColumns (scale)
open RKResearch.Certified.FiniteBranchSeparation (X_pow_dvd_of_trailing_mul)
open VerticalHistorical (I38JetQuotient i38JetMk i38JetMap i38_jet_mk_nil
  i38_jet_mk_eq_iff i38_jet_mk_zero_iff historicalUnprimitiveGate raw_gate_as_historical_unprimitive)
open VerticalCenter2Model (gateOf rawGate)

section Scalar
variable {R S : Type*} [CommRing R] [CommRing S]

def quadraticClockJetScalar (o d affineV gammaV q₀ q₁ q₂ U P Q V : R) : R :=
  let s:=(12+4*o)*q₀
  let b:=2*q₁-(4-o)*q₀
  let c:=d*q₂-affineV*q₀
  gammaV*(q₀*(s*U+b*P))+c*(s*Q+b*V)

def quadraticW0ClockJetTapeRead (t z : R) : R :=
  let read:=fun P : QuadraticTimeTapes=>quadraticTapeRead t z (quadraticTapePrefix 21 P)
  let q:=quadraticW0I3IncidenceOpeningQ 21 t z
  quadraticClockJetScalar (z^3-9*z) (quadraticW0Den:R)
    (read quadraticW0R2AffineTape)
    (quadraticTapeRead t z (quadraticW0R2GuardTape 21))
    (q 0) (q 1) (q 2) (read quadraticW0C0StrictTape) (read quadraticW0C1StrictTape)
    (read quadraticW0C2StrictRemainder) (read quadraticW0C3StrictRemainder)

private theorem clock_jet_tape_map (f : R→+*S) (t z : R) :
    f (quadraticW0ClockJetTapeRead t z)=quadraticW0ClockJetTapeRead (f t) (f z) := by
  have eq (i : Fin 3) :
      f (quadraticW0I3IncidenceOpeningQ 21 t z i)=quadraticW0I3IncidenceOpeningQ 21 (f t) (f z) i := by
    fin_cases i <;> simp [quadraticW0I3IncidenceOpeningQ,quadratic_tape_map,map_ofNat]
  simp only [quadraticW0ClockJetTapeRead,quadraticClockJetScalar,map_add,map_sub,map_mul,map_pow,
    map_ofNat,map_natCast,quadratic_tape_map,eq]

private def clock_jet_stripped_form (x y z U P Q V : R) : R :=
  x^2*U+x*y*P+x*z*Q+y*z*V

private theorem clock_jet_scalar_scale (u v d l x y z U P Q V : R)
    (gu : rearGuard u=2+4*u) :
    quadraticClockJetScalar (2*(u-1)) d (d*(3-v)) (d^6*rearGuard v) (l*x)
      (l*(rearGuard u*y+(3-u)*x)) (l*(rearGuard v*z+(3-v)*x))
      ((2*d)*U) ((2*d)*P) ((2*d^6)*Q) ((2*d^6)*V)=
      (4*d^7*l^2*rearGuard u*rearGuard v)*clock_jet_stripped_form x y z U P Q V := by
  rw [gu]
  simp only [quadraticClockJetScalar,clock_jet_stripped_form]
  ring

private theorem clock_jet_stripped_map (f : R→+*S) (x y z U P Q V : R) :
    f (clock_jet_stripped_form x y z U P Q V)=
      clock_jet_stripped_form (f x) (f y) (f z) (f U) (f P) (f Q) (f V) := by
  simp only [clock_jet_stripped_form,map_add,map_mul,map_pow]

private theorem clock_jet_laplace_a (c : Fin 4→Segre.Col R) :
    cofactors c 0*(c 0).a+cofactors c 1*(c 1).a+
      cofactors c 2*(c 2).a+cofactors c 3*(c 3).a=0 := by
  simp [cofactors,Segre.det]
  ring

private theorem clock_jet_laplace_product (s x y z w U P Q V : R)
    (h : (s*x)*U+(s*y)*P+(s*z)*Q+w*V=0) :
    V*((s*x)*w-(s*y)*(s*z))=
      -(s^2*clock_jet_stripped_form x y z U P Q V) := by
  unfold clock_jet_stripped_form
  linear_combination (s*x)*h

end Scalar

noncomputable def quadraticW0ClockJetInt : QuadraticI3FinalIntJet 20 :=
  quadraticW0ClockJetTapeRead (quadraticI3FinalIntTime 20) (quadraticI3FinalIntRad 20)

/-- The only new exact comparison: degree 0 through 20 in
time, over the already used integer quartic radical algebra. -/
def QuadraticW0ClockJetFit : Prop := quadraticW0ClockJetInt=0

variable {K : Type*} [Field K]

private theorem clock_jet_cut_scaled (P Q : K[X]) (n : ℕ) (le : n+21≤33)
    (h : (X:K[X])^33∣X^n*P-X^n*Q) :
    i38JetMk K 20 Q=i38JetMk K 20 P := by
  have hd:=dvd_trans (pow_dvd_pow (X:K[X]) le) h
  rw [pow_add,←mul_sub] at hd
  exact ((i38_jet_mk_eq_iff (n:=20) P Q).mpr
    ((mul_dvd_mul_iff_left (pow_ne_zero n (X_ne_zero (R:=K)))).mp hd)).symm

private theorem clock_jet_short_residual (u v x y z : K[X]) (q : Fin 4→K[X])
    (h0 : cofactors (normalized (X:K[X]) u v) 0=X^3*x)
    (h1 : cofactors (normalized (X:K[X]) u v) 1=X^3*y)
    (h2 : cofactors (normalized (X:K[X]) u v) 2=X^3*z)
    (q1 : (q 1).coeff 0=0) (q2 : (q 2).coeff 0=0)
    (fit : ∀ i : Fin 3,(X:K[X])^33∣quadraticNormalizedResidual X u v i-X^3*q i.castSucc) :
    let m:=i38JetMk K 20
    m (q 0)=m x ∧ m (q 1).divX=m (rearGuard u*y+(3-u)*x) ∧
      m (q 2).divX=m (rearGuard v*z+(3-v)*x) := by
  have sr0 : quadraticNormalizedResidual (X:K[X]) u v 0=X^3*x := h0
  have sr1 : quadraticNormalizedResidual (X:K[X]) u v 1=X^4*(rearGuard u*y+(3-u)*x) := by
    change X*rearGuard u*cofactors (normalized (X:K[X]) u v) 1+
      cut X u*cofactors (normalized (X:K[X]) u v) 0=_
    rw [h1,h0,cut]
    ring
  have sr2 : quadraticNormalizedResidual (X:K[X]) u v 2=X^4*(rearGuard v*z+(3-v)*x) := by
    change X*rearGuard v*cofactors (normalized (X:K[X]) u v) 2+
      cut X v*cofactors (normalized (X:K[X]) u v) 0=_
    rw [h2,h0,cut]
    ring
  have x1 : (X:K[X])*(q 1).divX=q 1 := by
    simpa only [q1,map_zero,add_zero] using X_mul_divX_add (q 1)
  have x2 : (X:K[X])*(q 2).divX=q 2 := by
    simpa only [q2,map_zero,add_zero] using X_mul_divX_add (q 2)
  have a0 : (X:K[X])^33∣quadraticNormalizedResidual X u v 0-X^3*q 0 := fit 0
  have a1 : (X:K[X])^33∣quadraticNormalizedResidual X u v 1-X^3*q 1 := fit 1
  have a2 : (X:K[X])^33∣quadraticNormalizedResidual X u v 2-X^3*q 2 := fit 2
  rw [sr0] at a0
  have q1shift : (X:K[X])^3*q 1=X^4*(q 1).divX := by
    calc
      _=X^3*(X*(q 1).divX) := congrArg (fun z:K[X]=>X^3*z) x1.symm
      _=_ := by rw [←mul_assoc,←pow_succ]
  have q2shift : (X:K[X])^3*q 2=X^4*(q 2).divX := by
    calc
      _=X^3*(X*(q 2).divX) := congrArg (fun z:K[X]=>X^3*z) x2.symm
      _=_ := by rw [←mul_assoc,←pow_succ]
  rw [sr1,q1shift] at a1
  rw [sr2,q2shift] at a2
  exact ⟨clock_jet_cut_scaled _ _ 3 (by decide) a0,
    clock_jet_cut_scaled _ _ 4 (by decide) a1,clock_jet_cut_scaled _ _ 4 (by decide) a2⟩

private theorem clock_jet_raw_order (c : Fin 4→Segre.Col K[X]) (x y z : K[X])
    (h0 : cofactors c 0=(X:K[X])^3*x) (h1 : cofactors c 1=(X:K[X])^3*y)
    (h2 : cofactors c 2=(X:K[X])^3*z) (rear : ((c 3).a).coeff 0≠0)
    (fit : (X:K[X])^21∣clock_jet_stripped_form x y z (c 0).a (c 1).a (c 2).a (c 3).a) :
    (X:K[X])^27∣gateOf (cofactors c) := by
  have h:=clock_jet_laplace_a c
  rw [h0,h1,h2] at h
  have eq : (c 3).a*gateOf (cofactors c)=
      -(((X:K[X])^3)^2*clock_jet_stripped_form x y z (c 0).a (c 1).a (c 2).a (c 3).a) := by
    rw [gateOf,h0,h1,h2]
    exact clock_jet_laplace_product (X^3) x y z (cofactors c 3) (c 0).a (c 1).a (c 2).a (c 3).a h
  have pow : (X:K[X])^27=((X:K[X])^3)^2*(X:K[X])^21 := by rw [←pow_mul,←pow_add]
  have d : (X:K[X])^27∣(c 3).a*gateOf (cofactors c) := by
    rw [eq,pow]
    exact dvd_neg.mpr (mul_dvd_mul_left _ fit)
  exact X_pow_dvd_of_trailing_mul _ _ rear 27 d

variable [CharZero K]

private theorem clock_jet_opening_read {R : Type*} [CommRing R] (m : K[X]→+*R)
    (nil : (m (X:K[X]))^21=0) (a b : K) (ha : a^2=2) (hb : b^2=3) :
    let q:=quadraticW0StrippedPolynomial a b ha hb
    let l:=C (quadraticW0R0SmallDen:K)
    let Q:=quadraticW0I3IncidenceOpeningQ 21 (m X) (m (C (a+b)))
    Q 0=m (l*q 0) ∧ Q 1=m (l*(q 1).divX) ∧ Q 2=m (l*(q 2).divX) := by
  let z:=C (a+b)
  let q:=quadraticW0StrippedPolynomial a b ha hb
  let l:=C (quadraticW0R0SmallDen:K)
  let Q:=quadraticW0I3IncidenceOpeningQ 21 (m X) (m z)
  have r (p : QuadraticTimeTapes) :
      quadraticTapeRead (m X) (m z) (quadraticTapePrefix 21 p)=
        m (quadraticTapeRead (X:K[X]) z p) :=
    (quadratic_tape_prefix_read_of_nil (m X) (m z) 21 p nil).trans
      (quadratic_tape_map m X z p).symm
  change Q 0=m (l*q 0) ∧ Q 1=m (l*(q 1).divX) ∧ Q 2=m (l*(q 2).divX)
  refine ⟨?_,?_,?_⟩
  · change quadraticTapeRead (m X) (m z) (quadraticTapePrefix 21 quadraticW0R0SmallTape)=_
    rw [r,quadratic_w0_r0_small_exact_read a b ha hb]
  · change 13*quadraticTapeRead (m X) (m z) (quadraticTapePrefix 21 quadraticW0R1SmallTape)=_
    rw [r]
    have h:=congrArg m (quadratic_w0_i3_short_q1_exact a b ha hb)
    simpa only [map_mul,map_ofNat] using h
  · change 13*quadraticTapeRead (m X) (m z) (quadraticTapePrefix 21 quadraticW0R2SmallTape)=_
    rw [r]
    have h:=congrArg m (quadratic_w0_i3_short_q2_exact a b ha hb)
    simpa only [map_mul,map_ofNat] using h

private theorem clock_jet_column_read (a b : K) (ha : a^2=2) (hb : b^2=3) :
    let m:=i38JetMk K 20
    let u:=C (1+a)
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    let d : K[X]:=C (quadraticW0Den:K)
    let c:=normalized X u v
    let read:=fun p=>quadraticTapeRead (m X) (m (C (a+b))) (quadraticTapePrefix 21 p)
    read quadraticW0C0StrictTape=m ((2*d)*(c 0).a) ∧
      read quadraticW0C1StrictTape=m ((2*d)*(c 1).a) ∧
      read quadraticW0C2StrictRemainder=m ((2*d^6)*(c 2).a) ∧
      read quadraticW0C3StrictRemainder=m ((2*d^6)*(c 3).a) := by
  let n:=i38JetMk K 32
  let m:=i38JetMk K 20
  let u:=C (1+a)
  let v:=quadraticJetCentre b (quadraticLiteralJet a b)
  let z:=C (a+b)
  let d : K[X]:=C (quadraticW0Den:K)
  let c:=normalized X u v
  let read:=fun p=>quadraticTapeRead (m X) (m z) (quadraticTapePrefix 21 p)
  have nil : (m (X:K[X]))^21=0 := i38_jet_mk_nil (K:=K) 20
  have nil33 : (m (X:K[X]))^33=0 := by
    rw [←map_pow]
    exact (i38_jet_mk_zero_iff (n:=20) _).mpr (pow_dvd_pow (X:K[X]) (by decide))
  let f:=w0I3PaidLift m nil33
  have cut (p : K[X]) : f (n p)=m p := w0_I3_paid_lift_mk m nil33 p
  have fm (i : Fin 4) : m ((c i).a)=(normalized (m X) (m u) (m v) i).a :=
    congrArg (fun p : Segre.Col (I38JetQuotient K 20)=>p.a) (normalized_map m X u v i)
  have fn (i : Fin 4) : f ((normalized (n X) (n u) (n v) i).a)=
      (normalized (m X) (m u) (m v) i).a := by
    have e:=congrArg (fun p : Segre.Col (I38JetQuotient K 20)=>p.a) (normalized_map f (n X) (n u) (n v) i)
    change f ((normalized (n X) (n u) (n v) i).a)=(normalized (f (n X)) (f (n u)) (f (n v)) i).a at e
    rw [cut,cut,cut] at e
    exact e
  have clip (i : Fin 4) (p : QuadraticTimeTapes)
      (h : quadraticTapeRead (n X) (n z) p=(2*(n d)^6)*(normalized (n X) (n u) (n v) i).a) :
      quadraticTapeRead (m X) (m z) p=(2*(m d)^6)*(normalized (m X) (m u) (m v) i).a := by
    simpa only [quadratic_tape_map,map_mul,map_pow,map_ofNat,cut,fn] using congrArg f h
  have finish (i : Fin 4) (k : ℕ) (p : QuadraticTimeTapes)
      (h : quadraticTapeRead (m X) (m z) p=(2*(m d)^k)*(normalized (m X) (m u) (m v) i).a) :
      read p=m ((2*d^k)*(c i).a) := by
    change quadraticTapeRead (m X) (m z) (quadraticTapePrefix 21 p)=_
    rw [quadratic_tape_prefix_read_of_nil (m X) (m z) 21 p nil,map_mul,map_mul,map_pow,map_ofNat,fm]
    exact h
  change read quadraticW0C0StrictTape=m ((2*d)*(c 0).a) ∧
    read quadraticW0C1StrictTape=m ((2*d)*(c 1).a) ∧ read quadraticW0C2StrictRemainder=m ((2*d^6)*(c 2).a) ∧
    read quadraticW0C3StrictRemainder=m ((2*d^6)*(c 3).a)
  refine ⟨?_,?_,finish 2 6 _ (clip 2 _ (actual_quadratic_W0_strict_c2_a_checked a b ha hb)),
    finish 3 6 _ (clip 3 _ (actual_quadratic_W0_strict_c3_a_checked a b ha hb))⟩
  · have h : quadraticTapeRead (m X) (m z) quadraticW0C0StrictTape=
        (2*m d)*(normalized (m X) (m u) (m v) 0).a :=
      actual_quadratic_W0_strict_c0_a_checked m a b ha hb
    have r:=finish 0 1 quadraticW0C0StrictTape (by simpa only [pow_one] using h)
    simpa only [pow_one] using r
  · have h : quadraticTapeRead (m X) (m z) quadraticW0C1StrictTape=
        (2*m d)*(normalized (m X) (m u) (m v) 1).a :=
      actual_quadratic_W0_strict_c1_a_checked m a b ha hb
    have r:=finish 1 1 quadraticW0C1StrictTape (by simpa only [pow_one] using h)
    simpa only [pow_one] using r

private theorem clock_jet_right_factors (a b : K) (ha : a^2=2) (hb : b^2=3) :
    let m:=i38JetMk K 20
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    let d : K[X]:=C (quadraticW0Den:K)
    let t:=m (X:K[X])
    let z:=m (C (a+b))
    quadraticTapeRead t z (quadraticTapePrefix 21 quadraticW0R2AffineTape)=m (d*(3-v)) ∧
      quadraticTapeRead t z (quadraticW0R2GuardTape 21)=m (d^6*rearGuard v) := by
  let m:=i38JetMk K 20
  let v:=quadraticJetCentre b (quadraticLiteralJet a b)
  let d : K[X]:=C (quadraticW0Den:K)
  let t:=m (X:K[X])
  let z:=m (C (a+b))
  have nil : t^21=0 := i38_jet_mk_nil (K:=K) 20
  let P:=quadraticW0I3IncidencePowerRead 21 t z
  have pf : QuadraticSharedPowerFit (m d) (m v) P :=
    actual_quadratic_W0_I3_incidence_power_fit 20 (by decide) a b ha hb
  have md : (quadraticW0Den:I38JetQuotient K 20)=m d :=
    (map_natCast (m.comp (C:K→+*K[X])) quadraticW0Den).symm
  have base : quadraticTapeRead t z quadraticW0Tape=(m d)*(m v) := by
    have e:=pf.one
    change quadraticTapeRead t z (quadraticTapePrefix 21 quadraticW0Tape)=_ at e
    rw [quadratic_tape_prefix_read_of_nil t z 21 quadraticW0Tape nil] at e
    exact e
  have bank (i : Fin 6) : quadraticTapeRead t z (quadraticW0PaidRemainders i)=P i :=
    (quadratic_tape_prefix_read_of_nil t z 21 _ nil).symm
  change quadraticTapeRead t z (quadraticTapePrefix 21 quadraticW0R2AffineTape)=m (d*(3-v)) ∧
      quadraticTapeRead t z (quadraticW0R2GuardTape 21)=m (d^6*rearGuard v)
  constructor
  · rw [quadratic_tape_prefix_read_of_nil t z 21 quadraticW0R2AffineTape nil,
      quadratic_w0_r2_affine_read,md,base,map_mul,map_sub,map_ofNat]
    ring
  · rw [quadratic_w0_r2_guard_read t z 21 nil,md,funext bank,quadratic_shared_guard_read _ _ P pf]
    simp only [map_mul,map_pow,rearGuard,map_sub,map_one,map_ofNat]

omit [CharZero K] in
private theorem clock_jet_left_guard (a : K) (ha : a^2=2) :
    rearGuard (1+a)=2+4*(1+a) := by
  let u:=1+a
  have hu : u^2=1+2*u := by dsimp only [u]; linear_combination ha
  have h2 : (u-1)^2=2 := by dsimp only [u]; linear_combination ha
  have h3 : u^3=2+5*u := by
    calc
      _=u*u^2 := by ring
      _=_ := by rw [hu]; linear_combination (2:K)*hu
  change rearGuard u=2+4*u
  rw [rearGuard,h3,h2]
  linear_combination (10:K)*hu

private theorem clock_jet_head_guards (a b : K) (ha : a^2=2) (hb : b^2=3) :
    let u : K[X]:=C (1+a)
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    quadraticCrossDiscriminant (v.coeff 0)=0 ∧ (wScale u*wScale v).coeff 0≠0 ∧
      (rearGuard u*rearGuard v).coeff 0≠0 := by
  let U:=1+a
  let V:=(3+b)/2
  let u : K[X]:=C U
  let v:=quadraticJetCentre b (quadraticLiteralJet a b)
  have hu : U^2-2*U-1=0 := by dsimp only [U]; linear_combination ha
  have hv : quadraticCrossDiscriminant V=0 := by
    dsimp only [V,quadraticCrossDiscriminant]
    linear_combination ((1:K)/2)*hb
  have u1 : U≠1 := by intro e; rw [e] at hu; norm_num at hu
  have u2 : U≠2 := by intro e; rw [e] at hu; norm_num at hu
  have v1 : V≠1 := by intro e; rw [e] at hv; norm_num [quadraticCrossDiscriminant] at hv
  have v2 : V≠2 := by intro e; rw [e] at hv; norm_num [quadraticCrossDiscriminant] at hv
  have vc : v.coeff 0=V := by
    simp only [v,V,quadraticJetCentre,coeff_add,coeff_C_zero,coeff_X_mul_zero,add_zero]
  let f:=evalRingHom (0:K)
  have fu : f u=U := eval_C
  have fv : f v=V := by simpa only [f,coe_evalRingHom,←coeff_zero_eq_eval_zero] using vc
  refine ⟨?_,?_,?_⟩
  · change quadraticCrossDiscriminant (v.coeff 0)=0
    rw [vc]
    exact hv
  · change (wScale u*wScale v).coeff 0≠0
    rw [coeff_zero_eq_eval_zero]
    change f (wScale u*wScale v)≠0
    rw [map_mul,cross_face_w_map,cross_face_w_map,fu,fv]
    exact mul_ne_zero (cross_clock_w_live U (sub_ne_zero.mpr u1) (sub_ne_zero.mpr u2))
      (cross_clock_w_live V (sub_ne_zero.mpr v1) (sub_ne_zero.mpr v2))
  · have h:=actual_quadratic_perturbed_guard_head a b ha hb v vc
    change (rearGuard u*rearGuard v).coeff 0≠0
    rw [h.1]
    exact h.2

private theorem clock_jet_fourth_head (u v : K[X]) (w : (wScale u*wScale v).coeff 0≠0) :
    ((normalized (X:K[X]) u v 3).a).coeff 0≠0 := by
  let f:=evalRingHom (0:K)
  have z : f (X:K[X])=0 := eval_X
  have e:=normalized_map f (X:K[X]) u v 3
  rw [z,normalized_at_zero] at e
  have r:=congrArg (fun c : Segre.Col K=>c.a) e
  change f ((normalized (X:K[X]) u v 3).a)=
      (scale (wScale (f u)*wScale (f v)) (Y (0:K) e23 e23)).a at r
  rw [quadratic_Y_E23_E23] at r
  change f ((normalized (X:K[X]) u v 3).a)=(wScale (f u)*wScale (f v))*(-8) at r
  have ww : wScale (f u)*wScale (f v)≠0 := by
    rw [←cross_face_w_map f u,←cross_face_w_map f v,←map_mul]
    change (wScale u*wScale v).eval 0≠0
    rwa [←coeff_zero_eq_eval_zero]
  -- The fourth-column strict head uses the characteristic-zero -8 unit.
  rw [coeff_zero_eq_eval_zero]
  change f ((normalized (X:K[X]) u v 3).a)≠0
  rw [r]
  exact mul_ne_zero ww (by norm_num)

private theorem clock_jet_packet_read (a b : K) (ha : a^2=2) (hb : b^2=3)
    (x y z : K[X])
    (h : let u:=C (1+a)
      let v:=quadraticJetCentre b (quadraticLiteralJet a b)
      let c:=normalized (X:K[X]) u v
      cofactors c 0=X^3*x ∧ cofactors c 1=X^3*y ∧ cofactors c 2=X^3*z) :
    let m:=i38JetMk K 20
    let u:=C (1+a)
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    let d : K[X]:=C (quadraticW0Den:K)
    let l : K[X]:=C (quadraticW0R0SmallDen:K)
    let c:=normalized (X:K[X]) u v
    quadraticW0ClockJetTapeRead (m X) (m (C (a+b)))=
      m ((4*d^7*l^2*rearGuard u*rearGuard v)*clock_jet_stripped_form x y z (c 0).a (c 1).a (c 2).a (c 3).a) := by
  let m:=i38JetMk K 20
  let u:=C (1+a)
  let v:=quadraticJetCentre b (quadraticLiteralJet a b)
  let d : K[X]:=C (quadraticW0Den:K)
  let l : K[X]:=C (quadraticW0R0SmallDen:K)
  let c:=normalized (X:K[X]) u v
  let t:=m (X:K[X])
  let rad:=m (C (a+b))
  let read:=fun p=>quadraticTapeRead t rad (quadraticTapePrefix 21 p)
  let Q:=quadraticW0I3IncidenceOpeningQ 21 t rad
  have nil : t^21=0 := i38_jet_mk_nil (K:=K) 20
  obtain ⟨h0,h1,h2⟩:=h
  obtain ⟨q1,q2⟩:=actual_quadratic_W0_short_input_zeros a b ha hb
  obtain ⟨q0r,q1r,q2r⟩:=clock_jet_short_residual u v x y z
    (quadraticW0StrippedPolynomial a b ha hb) h0 h1 h2 q1 q2
    (actual_quadratic_W0_three_residuals a b ha hb)
  obtain ⟨H0,H1,H2⟩:=clock_jet_opening_read m nil a b ha hb
  obtain ⟨affine,gamma⟩:=clock_jet_right_factors a b ha hb
  obtain ⟨c0,c1,c2,c3⟩:=clock_jet_column_read a b ha hb
  have guard_map (p : K[X]) : m (rearGuard p)=rearGuard (m p) := by
    simp only [rearGuard,map_mul,map_sub,map_pow,map_one,map_ofNat]
  have uG : rearGuard u=2+4*u := by
    simpa only [u,rearGuard,map_add,map_mul,map_sub,map_pow,map_one,map_ofNat] using
      congrArg (C : K→+*K[X]) (clock_jet_left_guard a ha)
  have muG : rearGuard (m u)=2+4*m u := by
    simpa only [guard_map,map_add,map_mul,map_ofNat] using congrArg m uG
  have o : rad^3-9*rad=2*(m u-1) := by
    have eh : (a+b)^3-9*(a+b)=2*a := by
      rw [mul_comm (2:K) a]
      exact (div_eq_iff (show (2:K)≠0 by norm_num)).mp (quadratic_coordinates_read a b ha hb).1
    have eq : rad^3-9*rad=2*m (C a) := by
      simpa only [RingHom.comp_apply,map_sub,map_mul,map_pow,map_ofNat,rad] using
        congrArg (m.comp (C:K→+*K[X])) eh
    have uM : m u=1+m (C a) := by simp only [u,map_add,map_one]
    rw [eq,uM]
    ring
  have md : (quadraticW0Den:I38JetQuotient K 20)=m d :=
    (map_natCast (m.comp (C:K→+*K[X])) quadraticW0Den).symm
  have e := clock_jet_scalar_scale (m u) (m v) (m d) (m l) (m x) (m y) (m z)
    (m (c 0).a) (m (c 1).a) (m (c 2).a) (m (c 3).a) muG
  change quadraticClockJetScalar (rad^3-9*rad) (quadraticW0Den:I38JetQuotient K 20)
      (read quadraticW0R2AffineTape) (quadraticTapeRead t rad (quadraticW0R2GuardTape 21))
      (Q 0) (Q 1) (Q 2) (read quadraticW0C0StrictTape) (read quadraticW0C1StrictTape)
      (read quadraticW0C2StrictRemainder) (read quadraticW0C3StrictRemainder)=
    m ((4*d^7*l^2*rearGuard u*rearGuard v)*clock_jet_stripped_form x y z (c 0).a (c 1).a (c 2).a (c 3).a)
  have A0 : read quadraticW0R2AffineTape=m (d*(3-v)) := affine
  have A1 : quadraticTapeRead t rad (quadraticW0R2GuardTape 21)=m (d^6*rearGuard v) := gamma
  have B0 : Q 0=m (l*quadraticW0StrippedPolynomial a b ha hb 0) := H0
  have B1 : Q 1=m (l*(quadraticW0StrippedPolynomial a b ha hb 1).divX) := H1
  have B2 : Q 2=m (l*(quadraticW0StrippedPolynomial a b ha hb 2).divX) := H2
  have C0 : read quadraticW0C0StrictTape=m ((2*d)*(c 0).a) := c0
  have C1 : read quadraticW0C1StrictTape=m ((2*d)*(c 1).a) := c1
  have C2 : read quadraticW0C2StrictRemainder=m ((2*d^6)*(c 2).a) := c2
  have C3 : read quadraticW0C3StrictRemainder=m ((2*d^6)*(c 3).a) := c3
  rw [o,md,A0,A1,B0,B1,B2,C0,C1,C2,C3]
  change m (quadraticW0StrippedPolynomial a b ha hb 0)=m x at q0r
  change m (quadraticW0StrippedPolynomial a b ha hb 1).divX=m (rearGuard u*y+(3-u)*x) at q1r
  change m (quadraticW0StrippedPolynomial a b ha hb 2).divX=m (rearGuard v*z+(3-v)*x) at q2r
  simp only [map_mul,map_pow,map_add,map_sub,map_ofNat,guard_map,q0r,q1r,q2r,clock_jet_stripped_map]
  simpa only [map_mul,map_pow,map_add,map_sub,map_ofNat,guard_map] using e

private theorem clock_jet_read_zero (a b : K) (ha : a^2=2) (hb : b^2=3)
    (fit : QuadraticW0ClockJetFit) :
    let m:=i38JetMk K 20
    quadraticW0ClockJetTapeRead (m X) (m (C (a+b)))=0 := by
  let f:=quadraticI3FinalIntRead a b ha hb
  let e:=i38JetMap f 20
  obtain ⟨ht,hz,_⟩:=i3_final_int_reads a b ha hb 20
  have h : e quadraticW0ClockJetInt=0 :=
    (congrArg e (show quadraticW0ClockJetInt=0 from fit)).trans (map_zero e)
  change e (quadraticW0ClockJetTapeRead (quadraticI3FinalIntTime 20) (quadraticI3FinalIntRad 20))=0 at h
  rw [clock_jet_tape_map,ht,hz] at h
  exact h

private theorem clock_jet_scale_head (u v : K[X]) (h : (rearGuard u*rearGuard v).coeff 0≠0) :
    let d : K[X]:=C (quadraticW0Den:K)
    let l : K[X]:=C (quadraticW0R0SmallDen:K)
    ((4*d^7*l^2*rearGuard u*rearGuard v):K[X]).coeff 0≠0 := by
  let d : K[X]:=C (quadraticW0Den:K)
  let l : K[X]:=C (quadraticW0R0SmallDen:K)
  have d0 : (quadraticW0Den:K)≠0 := Nat.cast_ne_zero.mpr (by simp [quadraticW0Den])
  have l0 : (quadraticW0R0SmallDen:K)≠0 := Nat.cast_ne_zero.mpr (by simp [quadraticW0R0SmallDen])
  change ((4*d^7*l^2*rearGuard u*rearGuard v):K[X]).coeff 0≠0
  rw [mul_assoc _ (rearGuard u) (rearGuard v),mul_coeff_zero]
  refine mul_ne_zero ?_ h
  rw [coeff_zero_eq_eval_zero]
  simp only [d,l,eval_mul,eval_pow,eval_C,eval_ofNat]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 7 d0)) (pow_ne_zero 2 l0)

omit [CharZero K] in
private theorem clock_jet_archive_eval (g u v : K[X]) :
    (archiveOppositeS g u).eval v=tensorValue g (u+v) (u*v) SymmetricSource.coefficients := by
  let f:=evalRingHom v
  have h:=FrontClock.map_tensor f (C g) (C u+X) (C u*X) SymmetricSource.coefficients
  rw [map_add,map_mul] at h
  simpa only [archiveOppositeS,f,coe_evalRingHom,eval_C,eval_X] using h

private theorem clock_jet_unscale_raw (a b : K) (F : (K[X])[X])
    (factor : quadraticClockChart a b=C ((X:K[X])^3)*F)
    (raw : let u:=C (1+a)
      let v:=quadraticJetCentre b (quadraticLiteralJet a b)
      (X:K[X])^27∣rawGate X u v) :
    (X:K[X])^18∣F.eval (quadraticLiteralJet a b) := by
  let u:=C (1+a)
  let jet:=quadraticLiteralJet a b
  let v:=quadraticJetCentre b jet
  let A : K[X]:=C ((2:K)^46*7^4)
  have ev : (quadraticClockChart a b).eval jet=(archiveOppositeS (X:K[X]) u).eval v := by
    simp only [quadraticClockChart,quadraticJetCentre,eval_comp,eval_add,eval_mul,eval_C,eval_X,u,v,jet]
  have hc : historicalUnprimitiveGate (X:K[X]) u v=A*(quadraticClockChart a b).eval jet := by
    rw [ev,clock_jet_archive_eval]
    simp only [historicalUnprimitiveGate,A,map_mul,map_pow,map_ofNat]
  have hR : rawGate (X:K[X]) u v=(X:K[X])^9*(A*F.eval jet) := by
    rw [raw_gate_as_historical_unprimitive,hc,factor,eval_mul,eval_C]
    ring
  have div : (X:K[X])^27∣rawGate X u v := raw
  rw [hR,show (27:ℕ)=9+18 from rfl,pow_add] at div
  have d := (mul_dvd_mul_iff_left (pow_ne_zero 9 (X_ne_zero (R:=K)))).mp div
  have live : A.coeff 0≠0 := by
    change (C ((2:K)^46*7^4)).coeff 0≠0
    rw [coeff_C_zero]
    exact mul_ne_zero (pow_ne_zero 46 (by norm_num)) (pow_ne_zero 4 (by norm_num))
  exact X_pow_dvd_of_trailing_mul _ _ live 18 d

/-- The existing crossed-face factor has the required eighteen-slot
literal jet once the single integer width-21 comparison is paid. -/
theorem actual_quadratic_W0_clock_jet_of_int_zero (a b : K) (ha : a^2=2) (hb : b^2=3)
    (F : (K[X])[X]) (factor : quadraticClockChart a b=C ((X:K[X])^3)*F)
    (fit : QuadraticW0ClockJetFit) :
    (X:K[X])^18∣F.eval (quadraticLiteralJet a b) := by
  let u:=C (1+a)
  let v:=quadraticJetCentre b (quadraticLiteralJet a b)
  let c:=normalized (X:K[X]) u v
  let d : K[X]:=C (quadraticW0Den:K)
  let l : K[X]:=C (quadraticW0R0SmallDen:K)
  let S : K[X]:=4*d^7*l^2*rearGuard u*rearGuard v
  obtain ⟨face,w,guards⟩:=clock_jet_head_guards a b ha hb
  obtain ⟨x,h0⟩:=quadratic_normalized_cofactors_order_three u v face w 0
  obtain ⟨y,h1⟩:=quadratic_normalized_cofactors_order_three u v face w 1
  obtain ⟨z,h2⟩:=quadratic_normalized_cofactors_order_three u v face w 2
  let E:=clock_jet_stripped_form x y z (c 0).a (c 1).a (c 2).a (c 3).a
  have read : quadraticW0ClockJetTapeRead (i38JetMk K 20 X) (i38JetMk K 20 (C (a+b)))=
      i38JetMk K 20 (S*E) := clock_jet_packet_read a b ha hb x y z ⟨h0,h1,h2⟩
  have scaled : (X:K[X])^21∣S*E :=
    (i38_jet_mk_zero_iff (n:=20) _).mp (read.symm.trans (clock_jet_read_zero a b ha hb fit))
  have guard : S.coeff 0≠0 := clock_jet_scale_head u v guards
  have he : (X:K[X])^21∣E := X_pow_dvd_of_trailing_mul S E guard 21 scaled
  have rear : ((c 3).a).coeff 0≠0 := clock_jet_fourth_head u v w
  exact clock_jet_unscale_raw a b F factor (clock_jet_raw_order c x y z h0 h1 h2 rear he)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
