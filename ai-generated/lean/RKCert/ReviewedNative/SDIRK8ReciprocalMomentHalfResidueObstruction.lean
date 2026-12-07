module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentKernel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! The final finite ordinary half-chart residue obstruction. This
is only the 3×3 reduced matrix, with both possible fourth residues;
the actual row and unit-scale transport is a separate theorem. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment

variable {R : Type*} [CommRing R]

def ordinaryForwardPoly (u a : R) :=
  -6*(1+u)+30*a+(15*u-42)*a^2+(10-4*u)*a^3

def halfResidueRow (u a : R) : Vec3 R :=
  ⟨ordinaryForwardPoly u a*(13*a+6),7*(2+4*u)*a^3,-7*(2+4*u)*a^4⟩

theorem det3_scale_rows (s t w : R) (a b c : Vec3 R) :
    det3 (Vec3.scale s a) (Vec3.scale t b) (Vec3.scale w c)=s*t*w*det3 a b c := by
  unfold det3 Vec3.scale
  ring

/-- The exact determinants reduce to 236 (third residue 1) and
158 (third residue 2), so neither can vanish in any extension
of the prime residue field. -/
theorem half_residue_det_ne [Nontrivial R] (hp : (1031:R)=0) (k : R)
    (centers : k=1 ∨ k=2) :
    det3 (halfResidueRow 559 (1+559)) (halfResidueRow 559 (1+2*559))
      (halfResidueRow 559 k)≠0 := by
  rcases centers with rfl|rfl
  · have e : det3 (halfResidueRow (559:R) (1+559))
        (halfResidueRow 559 (1+2*559)) (halfResidueRow 559 1)=
        236+1031*437021052087667176049067746124:=by
      norm_num [halfResidueRow,ordinaryForwardPoly,det3]
    rw [e,hp,zero_mul,add_zero]
    intro z
    have unit : (236:R)*948=1+1031*217:=by norm_num
    rw [z,zero_mul,hp,zero_mul,add_zero] at unit
    exact zero_ne_one unit
  · have e : det3 (halfResidueRow (559:R) (1+559))
        (halfResidueRow 559 (1+2*559)) (halfResidueRow 559 2)=
        158+1031*(-3063271763974200864170777878258):=by
      norm_num [halfResidueRow,ordinaryForwardPoly,det3]
    rw [e,hp,zero_mul,add_zero]
    intro z
    have unit : (158:R)*385=1+1031*59:=by norm_num
    rw [z,zero_mul,hp,zero_mul,add_zero] at unit
    exact zero_ne_one unit

theorem half_scaled_residue_det_ne [IsDomain R] (hp : (1031:R)=0)
    (u k s0 s1 s2 : R) (orientation : u=559) (centers : k=1 ∨ k=2)
    (n0 : s0≠0) (n1 : s1≠0) (n2 : s2≠0) :
    det3 (Vec3.scale s0 (halfResidueRow u (1+u)))
      (Vec3.scale s1 (halfResidueRow u (1+2*u)))
      (Vec3.scale s2 (halfResidueRow u k))≠0 := by
  rw [det3_scale_rows,orientation]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero n0 n1) n2) (half_residue_det_ne hp k centers)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
