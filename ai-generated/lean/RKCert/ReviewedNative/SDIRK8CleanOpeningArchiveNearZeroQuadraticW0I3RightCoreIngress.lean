module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3RightFrontPairBank
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftMassIngress
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftIngress
import Mathlib.Tactic.Ring

@[expose] public section

/-! Actual right ingress under any polynomial ring hom. In
particular the already checked widths 16 and 15 may be used
without new V powers. Only the original q1 shift is read. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial
open ArchiveQ0.ExteriorPencil (Kernels)
open ArchiveQ0.ExteriorPencil.NormalizedColumns (W)

section Ring
variable {R S : Type*} [CommRing R] [CommRing S]

private theorem i3_defect_core_sub (g v u q0 q1 : R) :
    quadraticI3LeftDefectCore g v u q0 q1=
      4*quadraticI3LeftMassCore g v u q0 q1-quadraticI3LeftCore g v u q0 q1 := by
  rw [quadratic_I3_left_core_mass_defect]
  ring

theorem quadratic_I3_left_defect_core_map (f : R→+*S) (g v u q0 q1 : R) :
    f (quadraticI3LeftDefectCore g v u q0 q1)=
      quadraticI3LeftDefectCore (f g) (f v) (f u) (f q0) (f q1) := by
  rw [i3_defect_core_sub g v u q0 q1,map_sub,map_mul,map_ofNat,quadratic_I3_left_mass_core_map,
    quadratic_I3_left_core_map,←i3_defect_core_sub (f g) (f v) (f u) (f q0) (f q1)]

def quadraticI3RightFrontCombination (bank : R→Kernels R→Fin 6→R)
    (g u q0 q1 : R) (p : Fin 6→R) : R :=
  q0*quadraticI3SixPairSum (bank g (quadraticI3RearClockDeflated g (quadraticI3RearPairs u))) p-
    q1*quadraticI3SixPairSum (bank g (W g u)) p

theorem quadratic_I3_right_combination_grade (g u v d l q0 q1 : R) (p : Fin 6→R)
    (fit : QuadraticSharedPowerFit d v p) :
    quadraticI3RightFrontCombination quadraticI3FrontMassBank g u (l*q0) (l*q1) (quadraticSharedPairs d p)=
      l*d^6*quadraticI3LeftMassCore g v u q0 q1 ∧
    quadraticI3RightFrontCombination quadraticI3FrontDefectBank g u (l*q0) (l*q1) (quadraticSharedPairs d p)=
      l*d^6*quadraticI3LeftDefectCore g v u q0 q1 := by
  obtain ⟨Mn,Fn⟩:=quadratic_I3_shared_front_pair_grade g d v p fit
    (quadraticI3RearClockDeflated g (quadraticI3RearPairs u))
  obtain ⟨Mw,Fw⟩:=quadratic_I3_shared_front_pair_grade g d v p fit (W g u)
  constructor
  · simp only [quadraticI3RightFrontCombination,Mn,Mw,quadraticI3LeftMassCore]
    ring
  · simp only [quadraticI3RightFrontCombination,Fn,Fw,quadraticI3LeftDefectCore]
    ring

end Ring

variable {K R : Type*} [Field K] [CharZero K] [CommRing R]

theorem quadratic_w0_i3_short_q1_exact (a b : K) (ha : a^2=2) (hb : b^2=3) :
    (13:K[X])*quadraticTapeRead X (C (a+b)) quadraticW0R1SmallTape=
      C (quadraticW0R0SmallDen:K)*(quadraticW0StrippedPolynomial a b ha hb 1).divX := by
  have e:=congrArg (fun p : K[X]=>p.divX) (quadratic_w0_r1_small_exact_read a b ha hb)
  rw [i3_left_divX_X_mul,divX_C_mul] at e
  have hL : (quadraticW0R0SmallDen:K)=13*(quadraticW0R1SmallDen:K) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using
      congrArg (fun n : ℕ=>(n:K)) quadratic_w0_r1_common_den_down
  have hC : (13:K[X])*C (quadraticW0R1SmallDen:K)=C (quadraticW0R0SmallDen:K) := by
    rw [show (13:K[X])=C (13:K) from (map_ofNat (C:K→+*K[X]) 13).symm,←map_mul,←hL]
  rw [e,←mul_assoc,hC]

theorem actual_quadratic_W0_I3_right_core_ingress (m : K[X]→+*R)
    (a b : K) (ha : a^2=2) (hb : b^2=3) (p : Fin 6→R)
    (fit : QuadraticSharedPowerFit (m (C (quadraticW0Den:K)))
      (m (quadraticJetCentre b (quadraticLiteralJet a b))) p) :
    let g:=m X
    let z:=m (C (a+b))
    let u:=C (1+a)
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    let q:=quadraticW0StrippedPolynomial a b ha hb
    let S : K[X]:=C ((quadraticW0R0SmallDen:K)*(quadraticW0Den:K)^6)
    let bank:=quadraticSharedPairs (m (C (quadraticW0Den:K))) p
    let q0:=quadraticTapeRead g z quadraticW0R0SmallTape
    let q1:=13*quadraticTapeRead g z quadraticW0R1SmallTape
    quadraticI3RightFrontCombination quadraticI3FrontMassBank g (m u) q0 q1 bank=
      m (S*quadraticI3LeftMassCore X v u (q 0) (q 1).divX) ∧
    quadraticI3RightFrontCombination quadraticI3FrontDefectBank g (m u) q0 q1 bank=
      m (S*quadraticI3LeftDefectCore X v u (q 0) (q 1).divX) := by
  let g:=m X
  let z:=m (C (a+b))
  let u : K[X]:=C (1+a)
  let v:=quadraticJetCentre b (quadraticLiteralJet a b)
  let q:=quadraticW0StrippedPolynomial a b ha hb
  let S : K[X]:=C ((quadraticW0R0SmallDen:K)*(quadraticW0Den:K)^6)
  let d:=m (C (quadraticW0Den:K))
  let l:=m (C (quadraticW0R0SmallDen:K))
  let q0:=quadraticTapeRead g z quadraticW0R0SmallTape
  let q1:=13*quadraticTapeRead g z quadraticW0R1SmallTape
  let bank:=quadraticSharedPairs d p
  have s : m S=l*d^6 := by
    dsimp only [S]
    rw [(C : K→+*K[X]).map_mul,(C : K→+*K[X]).map_pow,map_mul,map_pow] <;> rfl
  have q0Read : q0=l*m (q 0) := by
    have e:=congrArg m (quadratic_w0_r0_small_exact_read a b ha hb)
    rw [quadratic_tape_map,map_mul] at e
    exact e
  have q1Read : q1=l*m ((q 1).divX) := by
    have e:=congrArg m (quadratic_w0_i3_short_q1_exact a b ha hb)
    rw [map_mul,map_mul,map_ofNat,quadratic_tape_map] at e
    exact e
  obtain ⟨M,F⟩:=quadratic_I3_right_combination_grade g (m u) (m v) d l
    (m (q 0)) (m ((q 1).divX)) p fit
  change quadraticI3RightFrontCombination quadraticI3FrontMassBank g (m u) q0 q1 bank=
      m (S*quadraticI3LeftMassCore X v u (q 0) (q 1).divX) ∧
    quadraticI3RightFrontCombination quadraticI3FrontDefectBank g (m u) q0 q1 bank=
      m (S*quadraticI3LeftDefectCore X v u (q 0) (q 1).divX)
  constructor
  · rw [q0Read,q1Read,M,map_mul,s,quadratic_I3_left_mass_core_map]
  · rw [q0Read,q1Read,F,map_mul,s,quadratic_I3_left_defect_core_map]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
