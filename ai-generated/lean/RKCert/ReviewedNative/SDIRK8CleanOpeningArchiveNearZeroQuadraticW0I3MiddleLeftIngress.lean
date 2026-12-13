module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3MiddleLeftMap
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3ShortCut
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0PaidBank
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0CommonTargetRead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HCrossOne
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Tactic.Ring

@[expose] public section

/-! The actual W=0 left middle coordinate, in fifteen core slots.
Only the two prior signed input tapes and the paid v-power bank
are read. The outside X is restored over K[X], not cancelled
in the nilpotent quotient. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial SmallProjectiveCubicCut
open VerticalHistorical (I38JetQuotient i38JetMk i38_jet_mk_nil i38_jet_mk_eq_iff)

private noncomputable def i3_time15_from33 (K : Type*) [CommRing K] :
    I38JetQuotient K 32→+*I38JetQuotient K 14 :=
  Ideal.Quotient.factor
    (show Ideal.span {((X:K[X])^33)} ≤ Ideal.span {((X:K[X])^15)} from
      Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow (X:K[X]) (by decide)))

private theorem i3_time15_from33_mk {K : Type*} [CommRing K] (p : K[X]) :
    i3_time15_from33 K (i38JetMk K 32 p)=i38JetMk K 14 p := rfl

def quadraticW0I3LeftPowerTape (i : Fin 6) : QuadraticTimeTapes :=
  quadraticTapePrefix 15 (quadraticW0PaidRemainders i)

def quadraticW0I3LeftQ0Tape : QuadraticTimeTapes := quadraticTapePrefix 15 quadraticW0R0SmallTape
def quadraticW0I3LeftQ2Tape : QuadraticTimeTapes := quadraticTapePrefix 15 quadraticW0R2SmallTape

noncomputable def quadraticW0I3LeftPower15 {K : Type*} [Field K] (a b : K) :
    Fin 6→I38JetQuotient K 14 :=
  fun i=>quadraticTapeRead (i38JetMk K 14 X) (i38JetMk K 14 (C (a+b))) (quadraticW0I3LeftPowerTape i)

variable {K : Type*} [Field K] [CharZero K]

theorem actual_quadratic_W0_I3_left_power15 (a b : K) (ha : a^2=2) (hb : b^2=3) :
    QuadraticSharedPowerFit (i38JetMk K 14 (C (quadraticW0Den:K)))
      (i38JetMk K 14 (quadraticJetCentre b (quadraticLiteralJet a b))) (quadraticW0I3LeftPower15 a b) := by
  let m:=i38JetMk K 32
  let n:=i38JetMk K 14
  let f:=i3_time15_from33 K
  let D : K[X]:=C (quadraticW0Den:K)
  let v:=quadraticJetCentre b (quadraticLiteralJet a b)
  let z : K[X]:=C (a+b)
  have step (p : K[X]) : f (m p)=n p := i3_time15_from33_mk p
  have nil : (n (X:K[X]))^15=0 := i38_jet_mk_nil (K:=K) 14
  have mapped (i : Fin 6) : f (quadraticW0PaidPowerBank a b i)=quadraticW0I3LeftPower15 a b i := by
    change f (quadraticTapeRead (m X) (m z) (quadraticW0PaidRemainders i))=
      quadraticTapeRead (n X) (n z) (quadraticTapePrefix 15 (quadraticW0PaidRemainders i))
    rw [quadratic_tape_map,step X,step z,quadratic_tape_prefix_read_of_nil _ _ _ _ nil]
  have short (i : Fin 6) (k : ℕ)
      (h : quadraticW0PaidPowerBank a b i=(m D)^k*(m v)^k) :
      quadraticW0I3LeftPower15 a b i=(n D)^k*(n v)^k := by
    rw [←mapped i,h]
    simp only [map_mul,map_pow,step]
  have h:=actual_quadratic_w0_paid_power_bank a b ha hb
  constructor
  · simpa only [pow_one] using short 0 1 (by simpa only [pow_one] using h.one)
  · exact short 1 2 h.two
  · exact short 2 3 h.three
  · exact short 3 4 h.four
  · exact short 4 5 h.five
  · exact short 5 6 h.six

private theorem i3_left_divX_X_mul (p : K[X]) : ((X:K[X])*p).divX=p := by
  ext j
  simp only [coeff_divX,coeff_X_mul]

theorem quadratic_w0_i3_short_q2_exact (a b : K) (ha : a^2=2) (hb : b^2=3) :
    (13:K[X])*quadraticTapeRead X (C (a+b)) quadraticW0R2SmallTape=
      C (quadraticW0R0SmallDen:K)*(quadraticW0StrippedPolynomial a b ha hb 2).divX := by
  have e:=congrArg (fun p : K[X]=>p.divX) (quadratic_w0_r2_small_exact_read a b ha hb)
  rw [i3_left_divX_X_mul,divX_C_mul] at e
  have hL : (13:K)*(quadraticW0R2SmallDen:K)=(quadraticW0R0SmallDen:K) := by
    simp only [quadraticW0R2SmallDen,quadraticW0R0SmallDen,Nat.cast_pow,Nat.cast_ofNat]
    exact (pow_succ' (13:K) 29).symm
  have hC : (13:K[X])*C (quadraticW0R2SmallDen:K)=C (quadraticW0R0SmallDen:K) := by
    rw [show (13:K[X])=C (13:K) from (map_ofNat (C:K→+*K[X]) 13).symm,
      ←map_mul,hL]
  rw [e,←mul_assoc,hC]

theorem actual_quadratic_W0_I3_left_core_ingress (a b : K) (ha : a^2=2) (hb : b^2=3) :
    let m:=i38JetMk K 14
    let t:=m X
    let z:=m (C (a+b))
    let u:=C (1+a)
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    let q:=quadraticW0StrippedPolynomial a b ha hb
    let d:=m (C (quadraticW0Den:K))
    let P:=quadraticW0I3LeftPower15 a b
    quadraticTapeRead t z quadraticW0I3LeftQ0Tape*quadraticI3ScaledLeftClock t (m u) d P-
      (13*quadraticTapeRead t z quadraticW0I3LeftQ2Tape)*quadraticI3ScaledLeftWedge t (m u) d P=
      m (C ((quadraticW0R0SmallDen:K)*(quadraticW0Den:K)^6)*
        quadraticI3LeftCore X u v (q 0) (q 2).divX) := by
  let m:=i38JetMk K 14
  let t:=m (X:K[X])
  let z:=m (C (a+b))
  let u : K[X]:=C (1+a)
  let v:=quadraticJetCentre b (quadraticLiteralJet a b)
  let q:=quadraticW0StrippedPolynomial a b ha hb
  let d:=m (C (quadraticW0Den:K))
  let L:=m (C (quadraticW0R0SmallDen:K))
  let P:=quadraticW0I3LeftPower15 a b
  have nil : t^15=0 := i38_jet_mk_nil (K:=K) 14
  have q0Read : quadraticTapeRead t z quadraticW0I3LeftQ0Tape=L*m (q 0) := by
    rw [quadraticW0I3LeftQ0Tape,quadratic_tape_prefix_read_of_nil _ _ _ _ nil]
    change quadraticTapeRead (m X) (m (C (a+b))) quadraticW0R0SmallTape=L*m (q 0)
    rw [←quadratic_tape_map,quadratic_w0_r0_small_exact_read a b ha hb,map_mul] <;> rfl
  have q2Read : 13*quadraticTapeRead t z quadraticW0I3LeftQ2Tape=L*m ((q 2).divX) := by
    rw [quadraticW0I3LeftQ2Tape,quadratic_tape_prefix_read_of_nil _ _ _ _ nil]
    have e := congrArg m (quadratic_w0_i3_short_q2_exact a b ha hb)
    rw [map_mul,map_mul,map_ofNat,quadratic_tape_map] at e
    exact e
  obtain ⟨N,W⟩:=quadratic_I3_left_scaled_dots t (m u) d (m v) P
    (actual_quadratic_W0_I3_left_power15 a b ha hb)
  have s : m (C ((quadraticW0R0SmallDen:K)*(quadraticW0Den:K)^6))=L*d^6 := by
    rw [(C : K→+*K[X]).map_mul,(C : K→+*K[X]).map_pow,map_mul,map_pow] <;> rfl
  change quadraticTapeRead t z quadraticW0I3LeftQ0Tape*quadraticI3ScaledLeftClock t (m u) d P-
    (13*quadraticTapeRead t z quadraticW0I3LeftQ2Tape)*quadraticI3ScaledLeftWedge t (m u) d P=
    m (C ((quadraticW0R0SmallDen:K)*(quadraticW0Den:K)^6)*quadraticI3LeftCore X u v (q 0) (q 2).divX)
  rw [q0Read,q2Read,N,W,map_mul,s,quadratic_I3_left_core_map]
  change _=(L*d^6)*quadraticI3LeftCore t (m u) (m v) (m (q 0)) (m ((q 2).divX))
  unfold quadraticI3LeftCore
  ring

theorem actual_quadratic_W0_I3_left_coordinate_of_core (a b : K) (ha : a^2=2) (hb : b^2=3) (F : K[X])
    (h : let u:=C (1+a)
      let v:=quadraticJetCentre b (quadraticLiteralJet a b)
      let q:=quadraticW0StrippedPolynomial a b ha hb
      i38JetMk K 14
        (C ((quadraticW0R0SmallDen:K)*(quadraticW0Den:K)^6)*
          quadraticI3LeftCore X u v (q 0) (q 2).divX)=i38JetMk K 14 F) :
    let u:=C (1+a)
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    let q:=quadraticW0StrippedPolynomial a b ha hb
    (X:K[X])^16∣C ((quadraticW0R0SmallDen:K)*(quadraticW0Den:K)^6)*
      (quadraticI3ShortDeck u v q 3).x-X*F := by
  let u : K[X]:=C (1+a)
  let v:=quadraticJetCentre b (quadraticLiteralJet a b)
  let q:=quadraticW0StrippedPolynomial a b ha hb
  let c : K[X]:=C ((quadraticW0R0SmallDen:K)*(quadraticW0Den:K)^6)
  let G:=quadraticI3LeftCore X u v (q 0) (q 2).divX
  have hz : (q 2).coeff 0=0 := (actual_quadratic_W0_short_input_zeros a b ha hb).2
  have h15 : (X:K[X])^15∣c*G-F := (i38_jet_mk_eq_iff (n:=14) _ _).mp h
  change (X:K[X])^16∣c*(quadraticI3ShortDeck u v q 3).x-X*F
  rw [quadratic_I3_short_deck_left_x u v q hz]
  change (X:K[X])^16∣c*(X*G)-X*F
  rw [show c*(X*G)-X*F=X*(c*G-F) by ring,
    show (X:K[X])^16=X*X^15 from pow_succ' (X:K[X]) 15]
  exact mul_dvd_mul_left (X:K[X]) h15

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
