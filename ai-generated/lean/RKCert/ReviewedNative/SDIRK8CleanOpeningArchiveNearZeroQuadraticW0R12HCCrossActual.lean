module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HCCrossChecked
import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticFaceUnit
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! The exact checked H.c tape at the literal W=0 point in the
32-slot quotient. Its physical sign and scale are those of the
already checked arms; no new fit or numerical comparison. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial
open ArchiveQ0.ExteriorPencil.NormalizedColumns (normalized)
open VerticalHistorical (i38JetMk i38_jet_mk_nil)

theorem actual_quadratic_W0_h_c_read_32 {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3) :
    let m:=i38JetMk K 31
    let t:=m X
    let z:=m (C (a+b))
    let u:=m (C (1+a))
    let v:=m (quadraticJetCentre b (quadraticLiteralJet a b))
    let d:=m (C (quadraticW0Den:K))
    quadraticTapeRead t z quadraticW0R12HCCheckedTape=
      (4*d^7)*((normalized t u v 0).a*(normalized t u v 3).b-
               (normalized t u v 0).b*(normalized t u v 3).a) := by
  let m:=i38JetMk K 31
  let t:=m (X:K[X])
  let z:=m (C (a+b))
  let u:=m (C (1+a))
  let v:=m (quadraticJetCentre b (quadraticLiteralJet a b))
  let d:=m (C (quadraticW0Den:K))
  change quadraticTapeRead t z quadraticW0R12HCCheckedTape=
    (4*d^7)*((normalized t u v 0).a*(normalized t u v 3).b-
             (normalized t u v 0).b*(normalized t u v 3).a)
  have h:=biquad_modulus_vanishes a b ha hb
  have quartic : (a+b)^4=10*(a+b)^2-1 := by
    simp only [biquadraticModulus,eval₂_add,eval₂_sub,eval₂_mul,eval₂_pow,eval₂_X,
      eval₂_ofNat,eval₂_one,map_ofNat] at h
    linear_combination h
  let f:=m.comp (C:K→+*K[X])
  have rel : z^4=10*z^2-1 := by
    have e:=congrArg f quartic
    simpa only [map_pow,map_mul,map_sub,map_one,map_ofNat,f,RingHom.comp_apply,z] using e
  have nil : t^32=0 := i38_jet_mk_nil (K:=K) 31
  have arms : quadraticTapeRead t z quadraticW0C0StrictTape*
      quadraticTapeRead t z (quadraticTapePrefix 32 quadraticW0C3MassRemainder)-
    quadraticTapeRead t z quadraticW0C0MassTape*
      quadraticTapeRead t z (quadraticTapePrefix 32 quadraticW0C3StrictRemainder)=
    (4*d^7)*((normalized t u v 0).a*(normalized t u v 3).b-
             (normalized t u v 0).b*(normalized t u v 3).a) :=
    actual_quadratic_W0_h_c_arms_read_32 a b ha hb
  exact (quadratic_w0_r12_h_c_prefix_read t z rel nil).trans arms

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
