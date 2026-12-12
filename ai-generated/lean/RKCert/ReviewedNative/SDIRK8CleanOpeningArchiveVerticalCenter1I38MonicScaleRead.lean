module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38MonicGate
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1A01ResidueRead
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! The actual derivative scale has a small oriented residue
read through the paid A01 identity. This does not compare
any coefficients of the actual and recorded diagonal paths. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open VerticalCenter1Model (centerOneCubic center_one_gate_euler_balance)

variable {R S : Type*} [CommRing R] [IsDomain R] [CharZero R] [CommRing S] [IsDomain S]

theorem i38_monic_scale_eq_a01 (a u : R) (live : a≠0)
    (clean : u^2=1+2*u) (root : centerOneCubic u a=0) :
    i38MonicScale a u=-a^4*centerOneA01 a u := by
  have e : a^6*centerOneA01 a u=-(a^2*i38MonicScale a u) :=
    center_one_gate_euler_balance a u clean root
  apply mul_left_cancel₀ (pow_ne_zero 2 live)
  linear_combination e

theorem i38_monic_scale_oriented_read (f : R→+*S) (a u : R) (live : f a≠0)
    (clean : u^2=1+2*u) (root : centerOneCubic u a=0)
    (hp : (1031:S)=0) (orientation : f u=559) :
    f (i38MonicScale a u)=-(f a)^4*centerOneA01ResidueValue (f a) := by
  have ha : a≠0 := by
    intro dead
    exact live (by rw [dead,map_zero])
  rw [i38_monic_scale_eq_a01 a u ha clean root,map_mul,map_neg,map_pow,
    center_one_A01_oriented_read f a u clean root ha hp orientation]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
