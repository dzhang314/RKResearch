module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticR0C3ProjectionBank
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! A single actual width-33 adapter for column 3. The selected
small moment fit and four carries are independent premises.
This abstraction does not reprove any paid power or numeric limb. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial
open ArchiveQ0.ExteriorPencil.NormalizedColumns (normalized)
open VerticalHistorical (I38JetQuotient i38JetMk i38_jet_mk_nil)
open IntegerPolyRootReplay (ZP eval)
open IntegerPolyRootReplay.Packing (equalCheck)

def quadraticW0C3CarryCheck (base : ℕ) (w : Fin 6→Fin 2→ZP)
    (rem carry : QuadraticTimeTapes) (j : Fin 4) : Bool :=
  equalCheck base
    (quadraticC2FullExpr (quadraticC2TExpr (quadraticW0Den:ℤ) quadraticW0PaidRemainders) w j)
    (quadraticC2TargetExpr rem carry j)

variable {K : Type*} [Field K] [CharZero K]

theorem actual_quadratic_W0_c3_projection_of_carry (coord : QuadraticC3Coordinate)
    (a b : K) (ha : a^2=2) (hb : b^2=3) (base : ℕ)
    (w : Fin 6→Fin 2→ZP) (rem carry : QuadraticTimeTapes)
    (fitWeights : ∀ (g A : I38JetQuotient K 32) (i : Fin 6),
      eval (w i 0) g+A*eval (w i 1) g=
        -quadraticC3LeftWeight coord g A (quadraticC2Pair i).1 (quadraticC2Pair i).2)
    (checked : ∀ j : Fin 4,quadraticW0C3CarryCheck base w rem carry j=true) :
    let m:=i38JetMk K 32
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    let d:=m (C (quadraticW0Den:K))
    quadraticTapeRead (m X) (m (C (a+b))) rem=
      (2*d^6)*quadraticC3Select coord (normalized (m X) (m (C (1+a))) (m v) 3) := by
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
  have check : ∀ j : Fin 4,equalCheck base
      (quadraticC2FullExpr (quadraticC2TExpr (quadraticW0Den:ℤ) quadraticW0PaidRemainders) w j)
      (quadraticC2TargetExpr rem carry j)=true := checked
  have hcarry := quadratic_r0_packet_carry_read t z
    (fun j=>quadraticC2FullExpr (quadraticC2TExpr (quadraticW0Den:ℤ) quadraticW0PaidRemainders) w j)
    rem carry base (i38_jet_mk_nil (K:=K) 32) check
  have hread := quadratic_w0_c3_projection_circuit_of_neg_weights coord t aa z (quadraticW0Den:ℤ)
    quadraticW0PaidRemainders w hz ho haa (fitWeights t aa)
  rw [hd] at hread
  have fit : QuadraticSharedPowerFit d (m v) p:=actual_quadratic_w0_paid_power_bank a b ha hb
  have hc : quadraticTapeRead t z rem=
      2*quadraticC3Select coord (quadraticScaledColumns t (1+aa) d (p 0)
        (quadraticSharedPairs d p) 3) :=
    hcarry.symm.trans hread
  have col := quadratic_shared_columns_read t (1+aa) d (m v) p fit (3:Fin 4)
  change quadraticTapeRead t z rem=
    (2*d^6)*quadraticC3Select coord (normalized t (m (C (1+a:K))) (m v) 3)
  rw [hc,col,hu,quadratic_c3_select_scale]
  simp [quadraticColumnScale,mul_assoc]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
