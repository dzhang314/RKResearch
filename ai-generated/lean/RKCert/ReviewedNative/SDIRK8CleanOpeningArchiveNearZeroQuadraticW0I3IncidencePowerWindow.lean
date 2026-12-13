module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0PaidBank
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HCrossOne
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ShortRearSignedScale
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.FinCases

@[expose] public section

/-! One downward quotient map reuses the paid width-33 bank.
The ordinary incidence only observes the first five outputs. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open Polynomial
open VerticalHistorical (I38JetQuotient i38JetMk i38_jet_mk_nil i38_jet_mk_zero_iff)

def quadraticW0I3IncidencePowerRead {R : Type*} [CommRing R] (width : ℕ) (t z : R) : Fin 6→R :=
  fun i=>quadraticTapeRead t z (quadraticTapePrefix width (quadraticW0PaidRemainders i))

private noncomputable def w0I3PaidLift {K R : Type*} [CommRing K] [CommRing R]
    (m : K[X]→+*R) (nil : (m X)^33=0) : I38JetQuotient K 32→+*R :=
  AdjoinRoot.lift (m.comp (C : K→+*K[X])) (m X) (by rw [eval₂_pow,eval₂_X]; exact nil)

private theorem w0_I3_paid_lift_mk {K R : Type*} [CommRing K] [CommRing R]
    (m : K[X]→+*R) (nil : (m X)^33=0) (P : K[X]) :
    w0I3PaidLift m nil (i38JetMk K 32 P)=m P := by
  have e : eval₂RingHom (m.comp (C : K→+*K[X])) (m X)=m := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [coe_eval₂RingHom,eval₂_C,RingHom.comp_apply]
    · simp only [coe_eval₂RingHom,eval₂_X]
  rw [w0I3PaidLift,i38JetMk,AdjoinRoot.lift_mk]
  exact DFunLike.congr_fun e P

private theorem i3_graded_power_fit_map {R U : Type*} [CommRing R] [CommRing U] (f : R→+*U)
    {d v : R} {p : Fin 6→R} (h : QuadraticSharedPowerFit d v p) :
    QuadraticSharedPowerFit (f d) (f v) (fun i=>f (p i)) :=
  ⟨by simpa only [map_mul] using congrArg f h.one,
    by simpa only [map_mul,map_pow] using congrArg f h.two,
    by simpa only [map_mul,map_pow] using congrArg f h.three,
    by simpa only [map_mul,map_pow] using congrArg f h.four,
    by simpa only [map_mul,map_pow] using congrArg f h.five,
    by simpa only [map_mul,map_pow] using congrArg f h.six⟩

theorem actual_quadratic_W0_I3_incidence_power_fit {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (bound : n≤32) (a b : K) (ha : a^2=2) (hb : b^2=3) :
    let m:=i38JetMk K n
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    QuadraticSharedPowerFit (m (C (quadraticW0Den:K))) (m v)
      (quadraticW0I3IncidencePowerRead (n+1) (m X) (m (C (a+b)))) := by
  let m:=i38JetMk K n
  let v:=quadraticJetCentre b (quadraticLiteralJet a b)
  let z:=C (a+b)
  have nil : (m (X:K[X]))^(n+1)=0 := i38_jet_mk_nil (K:=K) n
  have div : (X:K[X])^(n+1)∣X^33 := pow_dvd_pow (X:K[X]) (Nat.succ_le_succ bound)
  have nil33 : (m (X:K[X]))^33=0 := by
    rw [←map_pow]
    exact (i38_jet_mk_zero_iff (n:=n) _).mpr div
  let F:=w0I3PaidLift m nil33
  have hF (P : K[X]) : F (i38JetMk K 32 P)=m P := w0_I3_paid_lift_mk m nil33 P
  have hP : (fun i=>F (quadraticW0PaidPowerBank a b i))=
      quadraticW0I3IncidencePowerRead (n+1) (m X) (m z) := by
    funext i
    change F (quadraticTapeRead (i38JetMk K 32 X) (i38JetMk K 32 z) (quadraticW0PaidRemainders i))=_
    simp only [quadratic_tape_map,hF,quadraticW0I3IncidencePowerRead,quadratic_tape_prefix_read_of_nil _ _ _ _ nil]
  have e:=i3_graded_power_fit_map F (actual_quadratic_w0_paid_power_bank a b ha hb)
  change QuadraticSharedPowerFit (m (C (quadraticW0Den:K))) (m v)
    (quadraticW0I3IncidencePowerRead (n+1) (m X) (m z))
  simpa only [hF,hP] using e

theorem actual_quadratic_W0_I3_incidence_power_read {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (bound : n≤32) (a b : K) (ha : a^2=2) (hb : b^2=3) :
    let m:=i38JetMk K n
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    let d : K[X]:=C (quadraticW0Den:K)
    (fun i=>m (quadraticI3ExactGradedPowers d v i))=
      quadraticW0I3IncidencePowerRead (n+1) (m X) (m (C (a+b))) := by
  let m:=i38JetMk K n
  let v:=quadraticJetCentre b (quadraticLiteralJet a b)
  let d : K[X]:=C (quadraticW0Den:K)
  let p:=quadraticW0I3IncidencePowerRead (n+1) (m X) (m (C (a+b)))
  have h : QuadraticSharedPowerFit (m d) (m v) p :=
    actual_quadratic_W0_I3_incidence_power_fit n bound a b ha hb
  change (fun i=>m (quadraticI3ExactGradedPowers d v i))=p
  have e : (fun i=>m (quadraticI3ExactGradedPowers d v i))=quadraticI3ExactGradedPowers (m d) (m v) := by
    funext i
    fin_cases i <;> simp [quadraticI3ExactGradedPowers]
  rw [e]
  funext i
  fin_cases i
  · exact h.one.symm
  · exact h.two.symm
  · exact h.three.symm
  · exact h.four.symm
  · exact h.five.symm
  · exact h.six.symm

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
