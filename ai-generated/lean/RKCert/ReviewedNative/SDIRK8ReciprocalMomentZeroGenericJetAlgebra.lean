module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentOrdinaryHead
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! The generic zero-chart first-order incidence is an exact
nilpotent-ring identity. The rear relation holds for arbitrary
nodal reads E,O, and the determinant is reduced by the clean
quadratic, without dividing differences of any stage clocks. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment

variable {R S : Type*} [CommRing R] [CommRing S]

def zeroGenericQuadratic (x w a : R) := a^2-2*a*x*(1+w*(1+a))

theorem zero_generic_bracket_jet (x w a E O : R) (nil : x^2=0) :
    momentZE (x*w) 1 (x-a) E O=
      zeroGenericQuadratic x w a*momentBE (x*w) 1 (x-a) E O := by
  have hp (n : ℕ) (hn : 2≤n) : x^n=0:=by
    rw [show n=2+(n-2) by omega,pow_add,nil,zero_mul]
  norm_num [momentZE,momentBE,momentRearD,momentRearT,momentRearP,momentBeta,momentFeed,
    momentS0,momentS1,momentS2,zeroGenericQuadratic]
  ring_nf
  simp (disch := omega) [hp]

def zeroGenericUnitRow (x u w a : R) : Vec3 R :=
  ⟨ordinaryForwardPoly u a,zeroGenericQuadratic x w a,(x-a)*zeroGenericQuadratic x w a⟩

def zeroGenericRow (x u w a : R) : Vec3 R :=
  ⟨ordinaryForwardPoly u a,(2+4*u)*zeroGenericQuadratic x w a,
    (2+4*u)*(x-a)*zeroGenericQuadratic x w a⟩

theorem zero_generic_row_jet (x u w a E O : R) (nil : x^2=0) :
    ordinaryMomentRow x u (x*w) a E O=
      Vec3.scale (momentBE (x*w) 1 (x-a) E O) (zeroGenericRow x u w a) := by
  have Z:=zero_generic_bracket_jet x w a E O nil
  apply Vec3.eq_fields
  · simp only [ordinaryMomentRow,Vec3.scale,zeroGenericRow]
    ring
  · simp only [ordinaryMomentRow,Vec3.scale,zeroGenericRow]
    rw [Z]
    ring
  · simp only [ordinaryMomentRow,Vec3.scale,zeroGenericRow]
    rw [Z]
    ring

theorem zero_generic_det_eps (x u w a b c : R) :
    det3 (zeroGenericRow x u w a) (zeroGenericRow x u w b) (zeroGenericRow x u w c)=
      (2+4*u)^2*det3 (zeroGenericUnitRow x u w a) (zeroGenericUnitRow x u w b)
        (zeroGenericUnitRow x u w c) := by
  unfold det3 zeroGenericRow zeroGenericUnitRow
  ring

private def cleanPower : ℕ→ℕ×ℕ
  | 0=>(1,0)
  | n+1=>((cleanPower n).2,(cleanPower n).1+2*(cleanPower n).2)

private theorem clean_power_value (u : R) (clean : u^2=1+2*u) (n : ℕ) :
    u^n=((cleanPower n).1:R)+((cleanPower n).2:R)*u := by
  induction n with
  | zero=>simp [cleanPower]
  | succ n ih=>
    rw [pow_succ,ih]
    simp only [cleanPower,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    linear_combination ((cleanPower n).2:R)*clean

/-- The third scaled physical clock is exactly 1−x*s. All terms
of order two in x disappear, leaving a single linear relation. -/
theorem zero_generic_det_jet (x u w s : R) (nil : x^2=0) (clean : u^2=1+2*u) :
    (2+6*u)*det3 (zeroGenericUnitRow x u w (1+u)) (zeroGenericUnitRow x u w (1+2*u))
      (zeroGenericUnitRow x u w (1-x*s))=
        x*(1680+4056*u)*((2+6*u)*s+(2-4*u)*(1+w)) := by
  have hp (n : ℕ) (hn : 2≤n) : x^n=0:=by
    rw [show n=2+(n-2) by omega,pow_add,nil,zero_mul]
  unfold zeroGenericUnitRow zeroGenericQuadratic ordinaryForwardPoly det3
  ring_nf
  simp (disch := omega) [hp,clean_power_value u clean,cleanPower]
  ring

def ordinaryHeadBE (x v : R) (d : Fin 6→R) (h : Head4 R) (i : Fin 3) : R :=
  momentBE v 1 (x-d (ordinarySite i))
    (ordinaryHeadE x (d 5) (ordinaryInterior d i) h)
    (ordinaryHeadO x (d (ordinarySite i)) (d 5) (ordinaryInterior d i) h)

theorem ordinaryHeadBE_map (f : R→+*S) (x v : R) (d : Fin 6→R) (h : Head4 R) (i : Fin 3) :
    f (ordinaryHeadBE x v d h i)=ordinaryHeadBE (f x) (f v) (fun j=>f (d j)) (h.map f) i := by
  simp [ordinaryHeadBE,ordinaryHeadE_map,ordinaryHeadO_map,ordinaryInterior_map,momentBE,
    momentRearD,momentBeta,momentFeed,momentS1,momentS2,map_ofNat]

theorem zero_base_rear_brackets (a last C : R) :
    momentBE 0 1 (-a) (C*last) (C*(a-last))= -4*C*a*(3+last) ∧
    momentZE 0 1 (-a) (C*last) (C*(a-last))= -4*C*a^3*(3+last) := by
  constructor
  · norm_num [momentBE,momentRearD,momentBeta,momentFeed,momentS1,momentS2,map_ofNat]
    ring
  · norm_num [momentZE,momentRearT,momentRearP,momentBeta,momentFeed,momentS0,momentS1,momentS2]
    ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
