module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3MiddleLeftMass
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftIngress
import Mathlib.Tactic.Ring

@[expose] public section

/-! Actual W=0 left z ingress at time width sixteen, not
fifteen. The six powers and two candidate cofactor tapes
are paid inputs; nothing is divided in the quotient. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial SmallProjectiveCubicCut
open VerticalHistorical (I38JetQuotient i38JetMk i38_jet_mk_nil i38_jet_mk_eq_iff)

private noncomputable def i3_mass_time16_from33 (K : Type*) [CommRing K] :
    I38JetQuotient K 32→+*I38JetQuotient K 15 :=
  Ideal.Quotient.factor
    (show Ideal.span {((X:K[X])^33)} ≤ Ideal.span {((X:K[X])^16)} from
      Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow (X:K[X]) (by decide)))

private theorem i3_mass_time16_from33_mk {K : Type*} [CommRing K] (p : K[X]) :
    i3_mass_time16_from33 K (i38JetMk K 32 p)=i38JetMk K 15 p := rfl

def quadraticW0I3LeftMassPowerTape (i : Fin 6) : QuadraticTimeTapes :=
  quadraticTapePrefix 16 (quadraticW0PaidRemainders i)

def quadraticW0I3LeftMassQ0Tape : QuadraticTimeTapes := quadraticTapePrefix 16 quadraticW0R0SmallTape
def quadraticW0I3LeftMassQ2Tape : QuadraticTimeTapes := quadraticTapePrefix 16 quadraticW0R2SmallTape

noncomputable def quadraticW0I3LeftMassPower16 {K : Type*} [Field K] (a b : K) :
    Fin 6→I38JetQuotient K 15 :=
  fun i=>quadraticTapeRead (i38JetMk K 15 X) (i38JetMk K 15 (C (a+b))) (quadraticW0I3LeftMassPowerTape i)

variable {K : Type*} [Field K] [CharZero K]

theorem actual_quadratic_W0_I3_left_mass_power16 (a b : K) (ha : a^2=2) (hb : b^2=3) :
    QuadraticSharedPowerFit (i38JetMk K 15 (C (quadraticW0Den:K)))
      (i38JetMk K 15 (quadraticJetCentre b (quadraticLiteralJet a b))) (quadraticW0I3LeftMassPower16 a b) := by
  let m:=i38JetMk K 32
  let n:=i38JetMk K 15
  let f:=i3_mass_time16_from33 K
  let D : K[X]:=C (quadraticW0Den:K)
  let v:=quadraticJetCentre b (quadraticLiteralJet a b)
  let z : K[X]:=C (a+b)
  have step (p : K[X]) : f (m p)=n p := i3_mass_time16_from33_mk p
  have nil : (n (X:K[X]))^16=0 := i38_jet_mk_nil (K:=K) 15
  have mapped (i : Fin 6) : f (quadraticW0PaidPowerBank a b i)=quadraticW0I3LeftMassPower16 a b i := by
    change f (quadraticTapeRead (m X) (m z) (quadraticW0PaidRemainders i))=
      quadraticTapeRead (n X) (n z) (quadraticTapePrefix 16 (quadraticW0PaidRemainders i))
    rw [quadratic_tape_map,step X,step z,quadratic_tape_prefix_read_of_nil _ _ _ _ nil]
  have short (i : Fin 6) (k : ℕ) (h : quadraticW0PaidPowerBank a b i=(m D)^k*(m v)^k) :
      quadraticW0I3LeftMassPower16 a b i=(n D)^k*(n v)^k := by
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

theorem actual_quadratic_W0_I3_left_z_ingress (a b : K) (ha : a^2=2) (hb : b^2=3) :
    let m:=i38JetMk K 15
    let t:=m X
    let z:=m (C (a+b))
    let u:=C (1+a)
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    let q:=quadraticW0StrippedPolynomial a b ha hb
    let d:=m (C (quadraticW0Den:K))
    let P:=quadraticW0I3LeftMassPower16 a b
    quadraticTapeRead t z quadraticW0I3LeftMassQ0Tape*quadraticI3ScaledLeftMassClock t (m u) d P-
      (13*quadraticTapeRead t z quadraticW0I3LeftMassQ2Tape)*quadraticI3ScaledLeftMassWedge t (m u) d P=
      m (C ((quadraticW0R0SmallDen:K)*(quadraticW0Den:K)^6)*(quadraticI3ShortDeck u v q 3).z) := by
  let m:=i38JetMk K 15
  let t:=m (X:K[X])
  let z:=m (C (a+b))
  let u : K[X]:=C (1+a)
  let v:=quadraticJetCentre b (quadraticLiteralJet a b)
  let q:=quadraticW0StrippedPolynomial a b ha hb
  let d:=m (C (quadraticW0Den:K))
  let L:=m (C (quadraticW0R0SmallDen:K))
  let P:=quadraticW0I3LeftMassPower16 a b
  have nil : t^16=0 := i38_jet_mk_nil (K:=K) 15
  have q0Read : quadraticTapeRead t z quadraticW0I3LeftMassQ0Tape=L*m (q 0) := by
    rw [quadraticW0I3LeftMassQ0Tape,quadratic_tape_prefix_read_of_nil _ _ _ _ nil]
    change quadraticTapeRead (m X) (m (C (a+b))) quadraticW0R0SmallTape=L*m (q 0)
    rw [←quadratic_tape_map,quadratic_w0_r0_small_exact_read a b ha hb,map_mul] <;> rfl
  have q2Read : 13*quadraticTapeRead t z quadraticW0I3LeftMassQ2Tape=L*m ((q 2).divX) := by
    rw [quadraticW0I3LeftMassQ2Tape,quadratic_tape_prefix_read_of_nil _ _ _ _ nil]
    have e:=congrArg m (quadratic_w0_i3_short_q2_exact a b ha hb)
    rw [map_mul,map_mul,map_ofNat,quadratic_tape_map] at e
    exact e
  obtain ⟨N,W⟩:=quadratic_I3_left_mass_scaled_dots t (m u) d (m v) P
    (actual_quadratic_W0_I3_left_mass_power16 a b ha hb)
  have s : m (C ((quadraticW0R0SmallDen:K)*(quadraticW0Den:K)^6))=L*d^6 := by
    rw [(C : K→+*K[X]).map_mul,(C : K→+*K[X]).map_pow,map_mul,map_pow] <;> rfl
  have hz : (q 2).coeff 0=0 := (actual_quadratic_W0_short_input_zeros a b ha hb).2
  change quadraticTapeRead t z quadraticW0I3LeftMassQ0Tape*quadraticI3ScaledLeftMassClock t (m u) d P-
    (13*quadraticTapeRead t z quadraticW0I3LeftMassQ2Tape)*quadraticI3ScaledLeftMassWedge t (m u) d P=
      m (C ((quadraticW0R0SmallDen:K)*(quadraticW0Den:K)^6)*(quadraticI3ShortDeck u v q 3).z)
  rw [quadratic_I3_short_deck_left_z u v q hz,q0Read,q2Read,N,W,map_mul,s,quadratic_I3_left_mass_core_map]
  change _=(L*d^6)*quadraticI3LeftMassCore t (m u) (m v) (m (q 0)) (m ((q 2).divX))
  unfold quadraticI3LeftMassCore
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
