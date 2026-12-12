module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C3StrictWeightsRead
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! The positive actual W=0 c3.a projection uses the same paid
right-W bank. Four literal carries are assumptions of this leaf.
The conclusion retains the full integer factor 2*d^6. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial
open ArchiveQ0.ExteriorPencil.NormalizedColumns (normalized)
open VerticalHistorical (I38JetQuotient i38JetMk i38_jet_mk_nil)
open RKResearch.Certified.PolynomialRankOneConstantColumns (scale)
open IntegerPolyRootReplay.Packing (equalCheck)

def quadraticW0C3StrictCheck (j : Fin 4) : Bool :=
  equalCheck quadraticW0C3StrictBase
    (quadraticC2FullExpr (quadraticC2TExpr (quadraticW0Den:ℤ) quadraticW0PaidRemainders)
      quadraticW0C3StrictWeights j)
    (quadraticC2TargetExpr quadraticW0C3StrictRemainder quadraticW0C3StrictCarry j)

variable {K : Type*} [Field K] [CharZero K]

theorem actual_quadratic_W0_strict_c3_a_of_carry (a b : K) (ha : a^2=2) (hb : b^2=3)
    (checked : ∀ j : Fin 4,quadraticW0C3StrictCheck j=true) :
    let m:=i38JetMk K 32
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    let d:=m (C (quadraticW0Den:K))
    quadraticTapeRead (m X) (m (C (a+b))) quadraticW0C3StrictRemainder=
      (2*d^6)*(normalized (m X) (m (C (1+a))) (m v) 3).a := by
  let m:=i38JetMk K 32
  let f:=m.comp (C:K→+*K[X])
  let t:=m X
  let z:=f (a+b)
  let aa:=f a
  let d:=f (quadraticW0Den:K)
  let v:=quadraticJetCentre b (quadraticLiteralJet a b)
  let p:=quadraticW0PaidPowerBank a b
  have root := biquad_modulus_vanishes a b ha hb
  have quartic : (a+b)^4=10*(a+b)^2-1 := by
    simp only [biquadraticModulus,eval₂_add,eval₂_sub,eval₂_mul,eval₂_pow,eval₂_X,
      eval₂_ofNat,eval₂_one,map_ofNat] at root
    linear_combination root
  have omega : (a+b)^3-9*(a+b)=2*a := by
    linear_combination (a+3*b)*ha+(3*a+b)*hb
  have hz : z^4=10*z^2-1 := by
    simpa only [z,map_pow,map_mul,map_sub,map_one,map_ofNat] using congrArg f quartic
  have ho : z^3-9*z=2*aa := by
    simpa only [z,aa,map_pow,map_mul,map_sub,map_ofNat] using congrArg f omega
  have haa : aa^2=2 := by
    simpa only [aa,map_pow,map_ofNat] using congrArg f ha
  have hd : ((quadraticW0Den:ℤ):I38JetQuotient K 32)=d := by
    simp only [Int.cast_natCast,d,map_natCast]
  have hu : 1+aa=m (C (1+a:K)) := by
    simp only [aa,f,RingHom.comp_apply,map_add,map_one]
  have check : ∀ j : Fin 4,equalCheck quadraticW0C3StrictBase
      (quadraticC2FullExpr (quadraticC2TExpr (quadraticW0Den:ℤ) quadraticW0PaidRemainders)
        quadraticW0C3StrictWeights j)
      (quadraticC2TargetExpr quadraticW0C3StrictRemainder quadraticW0C3StrictCarry j)=true := checked
  have hcarry := quadratic_r0_packet_carry_read t z
    (fun j=>quadraticC2FullExpr (quadraticC2TExpr (quadraticW0Den:ℤ) quadraticW0PaidRemainders)
      quadraticW0C3StrictWeights j) quadraticW0C3StrictRemainder quadraticW0C3StrictCarry
    quadraticW0C3StrictBase (i38_jet_mk_nil (K:=K) 32) check
  have hread := quadratic_w0_c3_strict_circuit_of_neg_weights t aa z (quadraticW0Den:ℤ)
    quadraticW0PaidRemainders quadraticW0C3StrictWeights hz ho haa (quadratic_w0_c3_strict_weight_read t aa)
  rw [hd] at hread
  have fit : QuadraticSharedPowerFit d (m v) p:=actual_quadratic_w0_paid_power_bank a b ha hb
  have hc : quadraticTapeRead t z quadraticW0C3StrictRemainder=
      2*(quadraticScaledColumns t (1+aa) d (p 0) (quadraticSharedPairs d p) 3).a :=
    hcarry.symm.trans hread
  have col := quadratic_shared_columns_read t (1+aa) d (m v) p fit (3:Fin 4)
  change quadraticTapeRead t z quadraticW0C3StrictRemainder=
    (2*d^6)*(normalized t (m (C (1+a:K))) (m v) 3).a
  rw [hc,col,hu]
  simp [quadraticColumnScale,scale,mul_assoc]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
