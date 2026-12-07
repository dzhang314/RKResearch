module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentMiddleCancellation
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentHeadAlgebra
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! Exact left-head shapes for the half-linear middle cancellation.
The unknown first correction is retained as a scalar, not expanded
into a cofactor quotient. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open PrincipalPower

variable {R : Type*} [CommRing R]

theorem beta_plus_one_principal [IsDomain R] (x B q0 q1 : R) (nx : x≠0)
    (unit : IsUnit q1) (near : Near x 2 q0 (-x*q1)) (fit : B*q0=x*q1) :
    x∣B+1 := by
  obtain ⟨k,e⟩:=near
  have p : (B+1)*q1=x*(B*k):=by
    apply mul_left_cancel₀ nx
    linear_combination B*e-fit
  apply dvd_mul_unit_cancel unit
  exact ⟨B*k,by linear_combination p⟩

theorem inverse_plus_one_principal (x B I : R) (inv : I*B=1) (near : x∣B+1) :
    x∣I+1 := by
  obtain ⟨k,e⟩:=near
  exact ⟨I*k,by linear_combination I*e-inv⟩

def linearLeftBase (x a b f g : R) : Head4 R :=
  ⟨1,0,(b-a)*x^2+x^3*f,x^3*g⟩

def linearLeftAlt (x b c e : R) : Head4 R :=
  ⟨0,1,x^2*c,-b*x^2+x^3*e⟩

theorem half_linear_left_shapes (x a b I d : R) (correction : I+1=x*d) :
    let l:=frontHead x a b
    let L1:=Head4.comb 1 l.shift (x*I) (leftStar x a b)
    let L0:=Head4.comb 1 (positiveBase x l) (-(a-1)*x) L1
    L1=linearLeftAlt x b (a*d) (2*b*d) ∧
      L0=linearLeftBase x a b (-(a-1)*a*d) (b*(a-2)-2*(a-1)*b*d*x) := by
  have e : I=x*d-1:=by linear_combination correction
  rw [e]
  constructor
  · apply Head4.eq_fields
    all_goals simp only [frontHead,leftStar,Head4.shift,Head4.comb,linearLeftAlt]
    all_goals ring
  · apply Head4.eq_fields
    all_goals simp only [frontHead,leftStar,Head4.shift,Head4.comb,positiveBase,linearLeftBase]
    all_goals ring

/-- The previously checked rank-one cancellation takes precisely
these head shapes. The two base E,C reads have the indicated common
x² factors with the same fourth right moment. -/
theorem linear_middle_head_reads (x lam a b c f g e : R) (r : Head4 R)
    (unit : IsUnit lam)
    (mass : (readPair (Head4.comb 1 (linearLeftAlt x b c e) (-lam)
      (linearLeftBase x a b f g)) r).m=0)
    (next : (readPair (Head4.comb 1 (linearLeftAlt x b c e) (-lam)
      (linearLeftBase x a b f g)) r).n=0)
    (clock : (readPair (Head4.comb 1 (linearLeftAlt x b c e) (-lam)
      (linearLeftBase x a b f g)) r).c=0)
    (base : (readPair (linearLeftBase x a b f g) r).m=
      x*(readPair (linearLeftBase x a b f g) r).n) :
    ∃ E C : R,
      (readPair (linearLeftBase x a b f g) r).n=x^2*((2*b-a)*r.eval 3+x*E) ∧
      (readPair (linearLeftBase x a b f g) r).c=x^2*((4*b-3*a)*r.eval 3+x*C) := by
  let d:=c-lam*(b-a)
  let u:=-lam*f
  let v:=e-lam*g
  have hI : r.eval 1-lam*r.eval 0+x^2*(d*r.eval 2-b*r.eval 3)+
      x^3*(u*r.eval 2+v*r.eval 3)=0:=by
    simp only [linearLeftBase,linearLeftAlt,Head4.comb,readPair] at mass
    unfold d u v
    linear_combination mass
  have hE : r.eval 2-lam*r.eval 1+x^2*(d*r.eval 3-b*r.eval 4)+
      x^3*(u*r.eval 3+v*r.eval 4)=0:=by
    simp only [linearLeftBase,linearLeftAlt,Head4.comb,readPair] at next
    unfold d u v
    linear_combination next
  have hC : 2*r.eval 2-lam*r.eval 1+x^2*(3*d*r.eval 3-4*b*r.eval 4)+
      x^3*(3*u*r.eval 3+4*v*r.eval 4)=0:=by
    simp only [linearLeftBase,linearLeftAlt,Head4.comb,readPair] at clock
    unfold d u v
    linear_combination clock
  have hbase : r.eval 0+(b-a)*x^2*r.eval 2+x^3*(f*r.eval 2+g*r.eval 3)=
      x*(r.eval 1+(b-a)*x^2*r.eval 3+x^3*(f*r.eval 3+g*r.eval 4)):=by
    simp only [linearLeftBase,readPair] at base
    linear_combination base
  obtain ⟨E,C,hNE,hNC⟩:=rank_one_middle_read x lam a b d
    (r.eval 0) (r.eval 1) (r.eval 2) (r.eval 3) (r.eval 4)
    (u*r.eval 2+v*r.eval 3) (u*r.eval 3+v*r.eval 4)
    (3*u*r.eval 3+4*v*r.eval 4)
    (f*r.eval 2+g*r.eval 3) (f*r.eval 3+g*r.eval 4)
    (3*f*r.eval 3+4*g*r.eval 4) unit hI hE hC hbase
  refine ⟨E,C,?_,?_⟩
  · simp only [linearLeftBase,readPair]
    linear_combination hNE
  · simp only [linearLeftBase,readPair]
    linear_combination hNC

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
