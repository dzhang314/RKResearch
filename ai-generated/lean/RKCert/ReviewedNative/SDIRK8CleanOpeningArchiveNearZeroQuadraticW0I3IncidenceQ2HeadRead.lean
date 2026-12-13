module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3IncidenceWidthFive
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3IncidenceQ2HeadCheck
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! The paid raw q₀/q₂ heads use the same exact multiplier 13^29.
The only cancellation below is by the nonzero scalar 2 in K. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open Polynomial
open IntegerPolyRootReplay (ZP)

variable {R : Type*} [CommRing R]

def quadraticI3ConstantRadicalRead (z : R) (p : Fin 4→ℤ) : R :=
  (p 0:R)+(p 1:R)*z+(p 2:R)*z^2+(p 3:R)*z^3

private theorem i3_const_radical_scale (z : R) (p : Fin 4→ℤ) (c : ℤ) :
    quadraticI3ConstantRadicalRead z (fun j=>p j*c)=(c:R)*quadraticI3ConstantRadicalRead z p := by
  simp only [quadraticI3ConstantRadicalRead,Int.cast_mul]
  ring

theorem quadratic_I3_q2_raw_head_quartic (z : R) (h4 : z^4=10*z^2-1) :
    (2:R)*quadraticI3ConstantRadicalRead z quadraticW0I3Q2HeadRaw=
      (12+11*z-z^3)*quadraticI3ConstantRadicalRead z quadraticW0I3Q0HeadRaw := by
  let p:=quadraticW0I3Q0HeadRaw
  let q:=quadraticW0I3Q2HeadRaw
  obtain ⟨a,b,c,d⟩:=quadratic_W0_I3_q2_head_four_linear
  let A : R:=p 0
  let B : R:=p 1
  let C : R:=p 2
  let D : R:=p 3
  have a' : (2:R)*(q 0:R)=12*A+B-D := by
    simpa only [map_mul,map_add,map_sub,map_ofNat,Int.coe_castRingHom] using congrArg (Int.castRingHom R) a
  have b' : (2:R)*(q 1:R)=12*B+11*A+C := by
    simpa only [map_mul,map_add,map_sub,map_ofNat,Int.coe_castRingHom] using congrArg (Int.castRingHom R) b
  have c' : (2:R)*(q 2:R)=12*C+B+11*D := by
    simpa only [map_mul,map_add,map_sub,map_ofNat,Int.coe_castRingHom] using congrArg (Int.castRingHom R) c
  have d' : (2:R)*(q 3:R)=12*D+C-A := by
    simpa only [map_mul,map_add,map_sub,map_ofNat,Int.coe_castRingHom] using congrArg (Int.castRingHom R) d
  have h5 : z^5=10*z^3-z := by
    calc
      _=z*z^4 := by ring
      _=_ := by rw [h4]; ring
  have h6 : z^6=99*z^2-10 := by
    calc
      _=z*z^5 := by ring
      _=10*z^4-z^2 := by rw [h5]; ring
      _=_ := by rw [h4]; ring
  change 2*((q 0:R)+(q 1:R)*z+(q 2:R)*z^2+(q 3:R)*z^3)=
    (12+11*z-z^3)*(A+B*z+C*z^2+D*z^3)
  calc
    _=2*(q 0:R)+(2*(q 1:R))*z+(2*(q 2:R))*z^2+(2*(q 3:R))*z^3 := by ring
    _=(12*A+B-D)+(12*B+11*A+C)*z+(12*C+B+11*D)*z^2+(12*D+C-A)*z^3 := by rw [a',b',c',d']
    _=(12+11*z-z^3)*(A+B*z+C*z^2+D*z^3) := by
      symm
      calc
        _=12*A+(12*B+11*A)*z+(12*C+11*B)*z^2+(12*D+11*C-A)*z^3+
            (11*D-B)*z^4-C*z^5-D*z^6 := by ring
        _=_ := by rw [h4,h5,h6]; ring

private theorem i3_eval_prefix_head (p : ZP) (n : ℕ) :
    IntegerPolyRootReplay.eval (p.take (n+1)) (0:R)=(p.getD 0 0:R) := by
  cases p <;> simp [List.getD,IntegerPolyRootReplay.eval,List.take]

private theorem i3_tape_head (z : R) (n : ℕ) (p : QuadraticTimeTapes) :
    quadraticTapeRead (0:R) z (quadraticTapePrefix (n+1) p)=
      quadraticI3ConstantRadicalRead z (fun j=>(p j).getD 0 0) := by
  simp only [quadraticTapeRead,quadraticTapePrefix,quadraticI3ConstantRadicalRead,i3_eval_prefix_head]

private theorem i3_R0_scaled_head (j : Fin 4) :
    (quadraticW0R0SmallTape j).getD 0 0=quadraticW0I3Q0HeadRaw j*(13:ℤ)^29 := by
  have e : quadraticW0R0DenExponent 0 j=1 := by fin_cases j <;> rfl
  rw [quadraticW0R0SmallTape,List.ofFn_succ]
  change quadraticW0R0SmallNumerator 0 j=_
  simp only [quadraticW0R0SmallNumerator,e,quadraticW0I3Q0HeadRaw,Nat.reduceSub]

private theorem i3_R2_scaled_head (j : Fin 4) :
    (quadraticW0R2SmallTape j).getD 0 0=quadraticW0I3Q2HeadRaw j*(13:ℤ)^28 := by
  have e : quadraticW0R2DenExponent 0 j=1 := by fin_cases j <;> rfl
  rw [quadraticW0R2SmallTape,List.ofFn_succ]
  change quadraticW0R2SmallNumerator 0 j=_
  simp only [quadraticW0R2SmallNumerator,e,quadraticW0I3Q2HeadRaw,Nat.reduceSub]
  rfl

theorem quadratic_I3_scaled_q02_heads (z : R) (n : ℕ) :
    let Q:=quadraticW0I3IncidenceOpeningQ (n+1) (0:R) z
    Q 0=(13:R)^29*quadraticI3ConstantRadicalRead z quadraticW0I3Q0HeadRaw ∧
      Q 2=(13:R)^29*quadraticI3ConstantRadicalRead z quadraticW0I3Q2HeadRaw := by
  constructor
  · change quadraticTapeRead (0:R) z (quadraticTapePrefix (n+1) quadraticW0R0SmallTape)=_
    rw [i3_tape_head,funext i3_R0_scaled_head,i3_const_radical_scale,Int.cast_pow,Int.cast_ofNat]
  · change (13:R)*quadraticTapeRead (0:R) z (quadraticTapePrefix (n+1) quadraticW0R2SmallTape)=_
    rw [i3_tape_head,funext i3_R2_scaled_head,i3_const_radical_scale,Int.cast_pow,Int.cast_ofNat,
      ←mul_assoc,←pow_succ']

theorem actual_quadratic_I3_q2_head_relation {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3) (n : ℕ) :
    let Q:=quadraticW0I3IncidenceOpeningQ (n+1) (0:K) (a+b)
    Q 2=(6+b)*Q 0 := by
  let z:=a+b
  let Q:=quadraticW0I3IncidenceOpeningQ (n+1) (0:K) z
  have h4 : z^4=10*z^2-1 := by
    have h:=biquad_modulus_vanishes a b ha hb
    simp only [biquadraticModulus,eval₂_add,eval₂_sub,eval₂_mul,eval₂_pow,eval₂_X,
      eval₂_ofNat,eval₂_one,map_ofNat] at h
    change (a+b)^4=10*(a+b)^2-1
    linear_combination h
  have hb' : 11*z-z^3=2*b := by
    change 11*(a+b)-(a+b)^3=2*b
    linear_combination -(a+3*b)*ha-(3*a+b)*hb
  obtain ⟨e0,e2⟩:=quadratic_I3_scaled_q02_heads z n
  have hh : 2*Q 2=(12+11*z-z^3)*Q 0 := by
    change 2*(quadraticW0I3IncidenceOpeningQ (n+1) 0 z 2)=
      (12+11*z-z^3)*quadraticW0I3IncidenceOpeningQ (n+1) 0 z 0
    rw [e0,e2]
    calc
      _=(13:K)^29*(2*quadraticI3ConstantRadicalRead z quadraticW0I3Q2HeadRaw) := by ring
      _=(13:K)^29*((12+11*z-z^3)*quadraticI3ConstantRadicalRead z quadraticW0I3Q0HeadRaw) := by
        rw [quadratic_I3_q2_raw_head_quartic z h4]
      _=_ := by ring
  change Q 2=(6+b)*Q 0
  apply mul_left_cancel₀ (show (2:K)≠0 by norm_num)
  calc
    _=(12+11*z-z^3)*Q 0 := hh
    _=(12+(11*z-z^3))*Q 0 := by ring
    _=_ := by rw [hb']; ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
