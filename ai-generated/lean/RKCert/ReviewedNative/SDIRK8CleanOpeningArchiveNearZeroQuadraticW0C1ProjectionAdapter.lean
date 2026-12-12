module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticR0C1ProjectionBank
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0TapeInput
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! Map the exact literal W=0 P₁ input into any target ring.
The signed column 1 read scales by 2*d, not 2*d^6. The four
plain packed equalities and short weight fit remain premises. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial
open ArchiveQ0.ExteriorPencil (Y)
open ArchiveQ0.ExteriorPencil.NormalizedColumns (W J normalized scaleKernel Y_scale_right)
open RKResearch.Certified.PolynomialRankOneConstantColumns (scale)
open IntegerPolyRootReplay (ZP)

def quadraticW0C1ExactCheck (base : ℕ) (w : Fin 6→Fin 2→ZP) (r : QuadraticTimeTapes)
    (j : Fin 4) : Bool :=
  quadraticC1ExactCheck base (quadraticW0Den:ℤ) quadraticW0Tape w r j

variable {K R : Type*} [Field K] [CharZero K] [CommRing R]

theorem actual_quadratic_W0_c1_projection_of_exact (coord : QuadraticC3Coordinate)
    (m : K[X]→+*R) (a b : K) (ha : a^2=2) (hb : b^2=3)
    (base : ℕ) (w : Fin 6→Fin 2→ZP) (r : QuadraticTimeTapes)
    (fitWeights : ∀ (g A : R) (i : Fin 6),
      IntegerPolyRootReplay.eval (w i 0) g+A*IntegerPolyRootReplay.eval (w i 1) g=
        -quadraticC3LeftWeight coord g A (quadraticC2Pair i).1 (quadraticC2Pair i).2)
    (checked : ∀ j : Fin 4,quadraticW0C1ExactCheck base w r j=true) :
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    let d:=m (C (quadraticW0Den:K))
    quadraticTapeRead (m X) (m (C (a+b))) r=
      (2*d)*quadraticC3Select coord (normalized (m X) (m (C (1+a))) (m v) 1) := by
  let f:=m.comp (C:K→+*K[X])
  let t:=m X
  let z:=f (a+b)
  let aa:=f a
  let d:=f (quadraticW0Den:K)
  let v:=quadraticJetCentre b (quadraticLiteralJet a b)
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
  have hd : ((quadraticW0Den:ℤ):R)=d := by
    simp only [Int.cast_natCast,d,map_natCast]
  have hu : 1+aa=m (C (1+a:K)) := by
    simp only [aa,f,RingHom.comp_apply,map_add,map_one]
  have hinput := congrArg m (actual_quadratic_w0_tape_exact a b ha hb)
  rw [quadratic_tape_map,map_mul] at hinput
  have p1 : quadraticTapeRead t z quadraticW0Tape=d*m v := hinput
  have hJ : quadraticScaledJ t d (quadraticTapeRead t z quadraticW0Tape)=
      scaleKernel d (J t (m v)) := by
    rw [p1,quadratic_scaled_J]
  have hpacked := quadratic_r0_j_packed_exact t z base (quadraticW0Den:ℤ) quadraticW0Tape w r checked
  have hread := quadratic_w0_c1_projection_circuit_of_neg_weights coord t aa z
    (quadraticW0Den:ℤ) quadraticW0Tape w hz ho haa (fitWeights t aa)
  rw [hd] at hread
  have hc : quadraticTapeRead t z r=
      2*quadraticC3Select coord (scale (-1)
        (Y t (W t (1+aa)) (quadraticScaledJ t d (quadraticTapeRead t z quadraticW0Tape)))) :=
    hpacked.symm.trans hread
  change quadraticTapeRead t z r=(2*d)*quadraticC3Select coord
    (scale (-1) (Y t (W t (m (C (1+a:K)))) (J t (m v))))
  rw [hc,hJ,Y_scale_right,hu]
  simp only [quadratic_c3_select_scale]
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
