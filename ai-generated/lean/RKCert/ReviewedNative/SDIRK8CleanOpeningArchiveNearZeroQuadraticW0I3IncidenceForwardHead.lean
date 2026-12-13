module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3IncidenceQ1HeadCheck
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3IncidenceQ2HeadRead
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3IncidenceQ2HeadRead
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! The forward cubic has an exact rank redundancy at the W=0
head. The scaled opening head and Vandermonde are kept literal;
neither Q0 nor any wedge is cancelled. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open Polynomial
variable {R : Type*} [CommRing R]

private theorem i3_q1_head_quartic (z : R) (h4 : z^4=10*z^2-1) :
    (4:R)*quadraticI3ConstantRadicalRead z quadraticW0I3Q1HeadRaw=
      (22-27*z+3*z^3)*quadraticI3ConstantRadicalRead z quadraticW0I3Q0HeadRaw := by
  let p:=quadraticW0I3Q0HeadRaw
  let q:=quadraticW0I3Q1HeadRaw
  obtain ⟨a,b,c,d⟩:=quadratic_W0_I3_q1_head_four_linear
  let A : R:=p 0
  let B : R:=p 1
  let C : R:=p 2
  let D : R:=p 3
  have a' : (4:R)*(q 0:R)=22*A-3*B-3*D := by
    simpa only [map_mul,map_add,map_sub,map_ofNat,Int.coe_castRingHom] using congrArg (Int.castRingHom R) a
  have b' : (4:R)*(q 1:R)=22*B-27*A-3*C := by
    simpa only [map_mul,map_add,map_sub,map_ofNat,Int.coe_castRingHom] using congrArg (Int.castRingHom R) b
  have c' : (4:R)*(q 2:R)=22*C+3*B+27*D := by
    simpa only [map_mul,map_add,map_sub,map_ofNat,Int.coe_castRingHom] using congrArg (Int.castRingHom R) c
  have d' : (4:R)*(q 3:R)=22*D+3*C+3*A := by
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
  change 4*((q 0:R)+(q 1:R)*z+(q 2:R)*z^2+(q 3:R)*z^3)=
    (22-27*z+3*z^3)*(A+B*z+C*z^2+D*z^3)
  calc
    _=4*(q 0:R)+(4*(q 1:R))*z+(4*(q 2:R))*z^2+(4*(q 3:R))*z^3 := by ring
    _=(22*A-3*B-3*D)+(22*B-27*A-3*C)*z+(22*C+3*B+27*D)*z^2+(22*D+3*C+3*A)*z^3 := by
      rw [a',b',c',d']
    _=(22-27*z+3*z^3)*(A+B*z+C*z^2+D*z^3) := by
      symm
      calc
        _=22*A+(22*B-27*A)*z+(22*C-27*B)*z^2+(22*D-27*C+3*A)*z^3+
            (-27*D+3*B)*z^4+3*C*z^5+3*D*z^6 := by ring
        _=_ := by rw [h4,h5,h6]; ring

private theorem i3_R1_scaled_head (j : Fin 4) :
    (quadraticW0R1SmallTape j).getD 0 0=quadraticW0I3Q1HeadRaw j*(13:ℤ)^28 := by
  have e : quadraticW0R1DenExponent 0 j=1 := by fin_cases j <;> rfl
  rw [quadraticW0R1SmallTape,List.ofFn_succ]
  change quadraticW0R1SmallNumerator 0 j=_
  simp only [quadraticW0R1SmallNumerator,e,quadraticW0I3Q1HeadRaw,Nat.reduceSub]
  rfl

theorem actual_quadratic_I3_q1_head_relation {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3) (n : ℕ) :
    let Q:=quadraticW0I3IncidenceOpeningQ (n+1) (0:K) (a+b)
    2*Q 1=(11+3*a)*Q 0 := by
  let z:=a+b
  let Q:=quadraticW0I3IncidenceOpeningQ (n+1) (0:K) z
  have h4 : z^4=10*z^2-1 := by
    have h:=biquad_modulus_vanishes a b ha hb
    simp only [biquadraticModulus,eval₂_add,eval₂_sub,eval₂_mul,eval₂_pow,eval₂_X,
      eval₂_ofNat,eval₂_one,map_ofNat] at h
    change (a+b)^4=10*(a+b)^2-1
    linear_combination h
  have ha' : z^3-9*z=2*a := by
    change (a+b)^3-9*(a+b)=2*a
    linear_combination (a+3*b)*ha+(3*a+b)*hb
  have e0:=(quadratic_I3_scaled_q02_heads z n).1
  have e1 : Q 1=(13:K)^29*quadraticI3ConstantRadicalRead z quadraticW0I3Q1HeadRaw := by
    change (13:K)*quadraticTapeRead (0:K) z (quadraticTapePrefix (n+1) quadraticW0R1SmallTape)=_
    rw [i3_tape_head,funext i3_R1_scaled_head,i3_const_radical_scale,Int.cast_pow,Int.cast_ofNat,
      ←mul_assoc,←pow_succ']
  have hh : 4*Q 1=(22-27*z+3*z^3)*Q 0 := by
    change 4*(quadraticW0I3IncidenceOpeningQ (n+1) 0 z 1)=
      (22-27*z+3*z^3)*quadraticW0I3IncidenceOpeningQ (n+1) 0 z 0
    change quadraticW0I3IncidenceOpeningQ (n+1) 0 z 1 = _ at e1
    rw [e0,e1]
    calc
      _=(13:K)^29*(4*quadraticI3ConstantRadicalRead z quadraticW0I3Q1HeadRaw) := by ring
      _=(13:K)^29*((22-27*z+3*z^3)*quadraticI3ConstantRadicalRead z quadraticW0I3Q0HeadRaw) := by
        rw [i3_q1_head_quartic z h4]
      _=_ := by ring
  change 2*Q 1=(11+3*a)*Q 0
  apply mul_left_cancel₀ (show (2:K)≠0 by norm_num)
  calc
    _=4*Q 1 := by ring
    _=(22-27*z+3*z^3)*Q 0 := hh
    _=(22+3*(z^3-9*z))*Q 0 := by ring
    _=_ := by rw [ha']; ring

theorem quadratic_I3_forward_head_signed_factor (a n m : Fin 3→R) :
    let W:=fun i j=>n i*m j-m i*n j
    let M:=m 0*m 1*m 2
    let N:=n 0*m 1*m 2+m 0*n 1*m 2+m 0*m 1*n 2
    quadraticI3SignedShort (fun i=>archiveForwardP a (n i) (m i)) (fun i=>(m i)^2) W=
      ((3*a 1-6*a 2)*M+(2*a 2)*N)*W 0 1*W 0 2*W 1 2 := by
  simp only [quadraticI3SignedShort,archiveForwardP]
  ring

theorem actual_quadratic_I3_forward_head_signed_zero {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3) (k : ℕ) :
    let o:=(a+b)^3-9*(a+b)
    let Q:=quadraticW0I3IncidenceOpeningQ (k+1) (0:K) (a+b)
    let n:=quadraticI3IncidenceOpeningNumerators o Q
    let m : Fin 3→K:=![2,1,Q 0]
    quadraticI3SignedShort (fun i=>archiveForwardP (quadraticI3IncidenceForward o) (n i) (m i))
      (fun i=>(m i)^2) (fun i j=>n i*m j-m i*n j)=0 := by
  let o:=(a+b)^3-9*(a+b)
  let Q:=quadraticW0I3IncidenceOpeningQ (k+1) (0:K) (a+b)
  let n:=quadraticI3IncidenceOpeningNumerators o Q
  let m : Fin 3→K:=![2,1,Q 0]
  let f:=quadraticI3IncidenceForward o
  let W:=fun i j=>n i*m j-m i*n j
  have hx : o=2*a := by
    change (a+b)^3-9*(a+b)=2*a
    linear_combination (a+3*b)*ha+(3*a+b)*hb
  have hQ : 2*Q 1=(11+3*a)*Q 0 := actual_quadratic_I3_q1_head_relation a b ha hb k
  have hN : n 0*m 1*m 2+m 0*n 1*m 2+m 0*m 1*n 2=(21+9*a)*Q 0 := by
    change (4+o)*1*Q 0+2*(3+o)*Q 0+2*1*Q 1=_
    simp only [mul_one]
    rw [hQ,hx]
    ring
  have hcoef : (3*f 1-6*f 2)*(m 0*m 1*m 2)+(2*f 2)*(n 0*m 1*m 2+m 0*n 1*m 2+m 0*m 1*n 2)=0 := by
    rw [hN]
    change (3*(-6+o)-6*(6-2*o))*(2*1*Q 0)+(2*(6-2*o))*((21+9*a)*Q 0)=0
    rw [hx]
    linear_combination (-72*Q 0)*ha
  change quadraticI3SignedShort (fun i=>archiveForwardP f (n i) (m i)) (fun i=>(m i)^2) W=0
  rw [quadratic_I3_forward_head_signed_factor f n m,hcoef,zero_mul,zero_mul,zero_mul]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
