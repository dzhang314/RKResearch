module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C1ProjectionAdapter
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C1Support
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C2StrictWeightsRead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C2MassWeightsRead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C2ClockWeightsRead
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! The new column zero has the already-paid positive left-J
weights of C2, and the already-paid affine right-J circuit of C1.
The positive stock column is scaled by exactly 2*d. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial
open ArchiveQ0.FrontSlot (wordBasis)
open ArchiveQ0.ExteriorPencil (Kernels Y contract exteriorValue exteriorPolar)
open ArchiveQ0.ExteriorPencil.NormalizedColumns (J normalized scaleKernel Y_scale_right)
open IntegerPolyRootReplay (ZP)

def quadraticW0C0Weights : QuadraticC3Coordinate→Fin 6→Fin 2→ZP
  | .strict => quadraticW0C2StrictWeights
  | .mass => quadraticW0C2MassWeights
  | .clock => quadraticW0C2ClockWeights

def quadraticW0C0WeightWidth : QuadraticC3Coordinate→ℕ
  | .strict => 7
  | .mass => 6
  | .clock => 6

def quadraticW0C0LeftWeight {R : Type*} [CommRing R]
    (coord : QuadraticC3Coordinate) (g a : R) : Kernels R :=
  match coord with
  | .strict => quadraticR0PairWeight (quadraticR0StrictMatrix g) (quadraticW0LeftJ g a)
  | .mass => quadraticR0PolarPairWeight quadraticR0MassMatrix
      (quadraticR0StrictMatrix g) (quadraticW0LeftJ g a)
  | .clock => quadraticR0PolarPairWeight quadraticR0ClockMatrix
      (quadraticR0StrictMatrix g) (quadraticW0LeftJ g a)

theorem quadratic_w0_c0_weight_read {R : Type*} [CommRing R]
    (coord : QuadraticC3Coordinate) (g a : R) (i : Fin 6) :
    IntegerPolyRootReplay.eval (quadraticW0C0Weights coord i 0) g+
      a*IntegerPolyRootReplay.eval (quadraticW0C0Weights coord i 1) g=
        quadraticW0C0LeftWeight coord g a (quadraticC2Pair i).1 (quadraticC2Pair i).2 := by
  cases coord
  · exact (quadratic_w0_c2_strict_weight_read g a i).symm
  · exact quadratic_w0_c2_mass_weight_read g a i
  · exact quadratic_w0_c2_clock_weight_read g a i

theorem quadratic_w0_c0_weight_length (coord : QuadraticC3Coordinate) (i : Fin 6) (k : Fin 2) :
    (quadraticW0C0Weights coord i k).length=quadraticW0C0WeightWidth coord := by
  cases coord <;> fin_cases i <;> fin_cases k <;> rfl

theorem quadratic_w0_c0_data_length (coord : QuadraticC3Coordinate) (j : Fin 4) :
    (IntegerPolyRootReplay.Packing.data
      (quadraticC1FullExpr (quadraticW0Den:ℤ) quadraticW0Tape (quadraticW0C0Weights coord) j)).length≤
      quadraticW0C0WeightWidth coord+22 :=
  quadratic_w0_c1_data_length _ _ (fun i k=>le_of_eq (quadratic_w0_c0_weight_length coord i k)) j

private theorem w0_c0_left_J_projected {R : Type*} [CommRing R] (coord : QuadraticC3Coordinate)
    (g a : R) (Q : Kernels R) :
    quadraticC3Select coord (Y g (J g (1+a)) Q)=
      contract (fun k l=>quadraticW0C0LeftWeight coord g a k l*Q k l) := by
  cases coord
  · change exteriorValue (wordBasis g [none]) (J g (1+a)) Q=_
    rw [quadratic_r0_strict_word_basis,quadratic_r0_left_J,quadratic_r0_exterior_projected]
    rfl
  · change exteriorPolar (wordBasis g []) (wordBasis g [none]) (J g (1+a)) Q=_
    rw [quadratic_r0_mass_word_basis,quadratic_r0_strict_word_basis,quadratic_r0_left_J,
      quadratic_r0_exterior_polar_projected]
    rfl
  · change exteriorPolar (wordBasis g [some 0]) (wordBasis g [none]) (J g (1+a)) Q=_
    rw [quadratic_r0_clock_word_basis,quadratic_r0_strict_word_basis,quadratic_r0_left_J,
      quadratic_r0_exterior_polar_projected]
    rfl

theorem quadratic_w0_c0_circuit_read {R : Type*} [CommRing R]
    (coord : QuadraticC3Coordinate) (t a z : R) (d : ℤ) (p : QuadraticTimeTapes)
    (hz : z^4=10*z^2-1) (ho : z^3-9*z=2*a) :
    quadraticC2ZRead z (fun j=>IntegerPolyRootReplay.Packing.read t
        (quadraticC1FullExpr d p (quadraticW0C0Weights coord) j))=
      2*quadraticC3Select coord (Y t (J t (1+a)) (quadraticScaledJ t (d:R) (quadraticTapeRead t z p))) := by
  rw [quadratic_r0_j_packet_read t a z d p _ hz ho,w0_c0_left_J_projected,
    quadratic_c2_contract_pairs]
  simp only [quadratic_w0_c0_weight_read,quadraticC2Sum]
  ring

def quadraticW0C0ExactCheck (coord : QuadraticC3Coordinate) (base : ℕ)
    (r : QuadraticTimeTapes) (j : Fin 4) : Bool :=
  quadraticW0C1ExactCheck base (quadraticW0C0Weights coord) r j

theorem actual_quadratic_W0_c0_projection_of_exact {K R : Type*} [Field K] [CharZero K] [CommRing R]
    (coord : QuadraticC3Coordinate) (m : K[X]→+*R) (a b : K) (ha : a^2=2) (hb : b^2=3)
    (base : ℕ) (r : QuadraticTimeTapes)
    (checked : ∀ j : Fin 4,quadraticW0C0ExactCheck coord base r j=true) :
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    let d:=m (C (quadraticW0Den:K))
    quadraticTapeRead (m X) (m (C (a+b))) r=
      (2*d)*quadraticC3Select coord (normalized (m X) (m (C (1+a))) (m v) 0) := by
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
  have hpacked := quadratic_r0_j_packed_exact t z base (quadraticW0Den:ℤ) quadraticW0Tape
    (quadraticW0C0Weights coord) r checked
  have hread := quadratic_w0_c0_circuit_read coord t aa z (quadraticW0Den:ℤ) quadraticW0Tape hz ho
  rw [hd] at hread
  have hc : quadraticTapeRead t z r=
      2*quadraticC3Select coord (Y t (J t (1+aa))
        (quadraticScaledJ t d (quadraticTapeRead t z quadraticW0Tape))) :=
    hpacked.symm.trans hread
  change quadraticTapeRead t z r=(2*d)*quadraticC3Select coord
    (Y t (J t (m (C (1+a:K)))) (J t (m v)))
  rw [hc,hJ,Y_scale_right,hu]
  simp only [quadratic_c3_select_scale]
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
