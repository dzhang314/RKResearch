module

public import Mathlib.Algebra.Ring.Units
public import Mathlib.Tactic.Ring

@[expose] public section

/-! The exact scalar parameter chart for the first moving Radau row.
No domain, characteristic-zero or reducedness hypothesis is used. -/
namespace RKResearch.Certified.Graded.DualMoment11

variable {R : Type*} [CommRing R]

/-- Clear both denominators of the low row reads. The taps are (d, λ). -/
def RadauReads (y t : R) (pair : R × R) : Prop :=
  2*(pair.1*y+pair.2*t)=y^2 ∧ 3*(pair.1*y^2+pair.2*t^2)=y^3

/-- Diagonal form of the weighted Vandermonde equations. -/
def RadauNormal (y t : R) (pair : R × R) : Prop :=
  (6*t*(t-y))*pair.2 = -y^3 ∧ (6*(t-y))*pair.1 = y*(3*t-2*y)

theorem RadauReads.normal {y t : R} {p : R × R} (reads : RadauReads y t p)
    (yu : IsUnit y) : RadauNormal y t p := by
  obtain ⟨e2,e3⟩ := reads
  constructor
  · calc
      6*t*(t-y)*p.2 = 2*(3*(p.1*y^2+p.2*t^2))-3*y*(2*(p.1*y+p.2*t)) := by ring
      _ = -y^3 := by rw [e2,e3]; ring
  · have zero : ((6*(t-y))*p.1-y*(3*t-2*y))*y=0 := by
      calc
        _ = 3*t*(2*(p.1*y+p.2*t))-2*(3*(p.1*y^2+p.2*t^2)) - y^2*(3*t-2*y) := by ring
        _ = 0 := by rw [e2,e3]; ring
    exact sub_eq_zero.mp (yu.mul_left_eq_zero.mp zero)

/-- Both parameter denominators (and six and the dirty tap) must be units. -/
theorem RadauReads.guards {y t : R} {p : R × R} (reads : RadauReads y t p)
    (yu : IsUnit y) : IsUnit (6:R) ∧ IsUnit t ∧ IsUnit (t-y) ∧ IsUnit p.2 := by
  have eq := (reads.normal yu).1
  have whole : IsUnit ((6*t*(t-y))*p.2) := eq.symm ▸ (yu.pow 3).neg
  have first := isUnit_of_mul_isUnit_left whole
  have second := isUnit_of_mul_isUnit_left first
  exact ⟨isUnit_of_mul_isUnit_left second,isUnit_of_mul_isUnit_right second,
    isUnit_of_mul_isUnit_right first,isUnit_of_mul_isUnit_right whole⟩

theorem RadauNormal.reads {y t : R} {p : R × R} (n : RadauNormal y t p)
    (six : IsUnit (6:R)) (sep : IsUnit (t-y)) : RadauReads y t p := by
  obtain ⟨l,d⟩ := n
  constructor
  · apply sub_eq_zero.mp
    apply (six.mul sep).mul_left_eq_zero.mp
    calc
      (2*(p.1*y+p.2*t)-y^2)*(6*(t-y)) =
        2*y*((6*(t-y))*p.1) + 2*((6*t*(t-y))*p.2) - y^2*(6*(t-y)) := by ring
      _ = 0 := by rw [l,d]; ring
  · apply sub_eq_zero.mp
    apply (six.mul sep).mul_left_eq_zero.mp
    calc
      (3*(p.1*y^2+p.2*t^2)-y^3)*(6*(t-y)) =
        3*y^2*((6*(t-y))*p.1) + 3*t*((6*t*(t-y))*p.2) - y^3*(6*(t-y)) := by ring
      _ = 0 := by rw [l,d]; ring

private theorem unit_solve {a : R} (u : IsUnit a) (b : R) : ∃! x : R, a*x=b := by
  obtain ⟨u,rfl⟩ := u
  refine ⟨(↑u⁻¹:R)*b,by simp,?_⟩
  intro z h
  rw [←h]
  simp

/-- The normalized Radau two-tap chart is exactly represented by inverting
6, t and t-y. For each admissible parameter its two taps are unique. -/
theorem radau_existsUnique_iff (y t : R) (yu : IsUnit y) :
    (∃! p : R × R, RadauReads y t p) ↔
    IsUnit (6:R) ∧ IsUnit t ∧ IsUnit (t-y) := by
  constructor
  · rintro ⟨p,reads,_⟩
    obtain ⟨six,tu,sep,_⟩ := reads.guards yu
    exact ⟨six,tu,sep⟩
  · rintro ⟨six,tu,sep⟩
    obtain ⟨l,le,lu⟩ := unit_solve ((six.mul tu).mul sep) (-y^3)
    obtain ⟨d,de,du⟩ := unit_solve (six.mul sep) (y*(3*t-2*y))
    refine ⟨(d,l),RadauNormal.reads (p:=(d,l)) ⟨le,de⟩ six sep,?_⟩
    intro p hp
    obtain ⟨eL,eD⟩ := hp.normal yu
    exact Prod.ext (du _ eD) (lu _ eL)

end RKResearch.Certified.Graded.DualMoment11

#print axioms RKResearch.Certified.Graded.DualMoment11.radau_existsUnique_iff
