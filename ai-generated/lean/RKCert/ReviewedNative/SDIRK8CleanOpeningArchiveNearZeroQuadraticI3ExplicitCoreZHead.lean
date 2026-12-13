module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3IncidenceWidthFive
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! At time zero the divided Z head depends on a single
rear bracket. In both first tails, the two middle changes
and the other opening slopes cancel in the bracket. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open SmallProjectiveCubicCut
open IntegralWord (mass)

variable {R : Type*} [CommRing R]

theorem quadratic_I3_explicit_eo_tail_zero_face (m n l Q2 Lx Lz P F : R) (a b : Pair R) (h : Fin 3→R) :
    let e:=quadraticI3ExplicitEO 0 m n l Q2 Lx Lz P F a b h
    let B:=Lz*P
    let A:=Lx*P
    let J:= -4*B+A+Lz*F
    let D:=a.z*b.z
    let s:=a.x*b.z+a.z*b.x
    let H:=h 1
    let U:=2*h 2
    e.1.2=l*D*(288*B*H+144*J*U-336*A*U)-192*l*s*B*U-144*Q2*D*B*U ∧
      e.2.2= -(m*l)*(D*(-144*B*H+144*B*U-48*J*U+112*A*U)+64*s*B*U)-
        (n*l+m*Q2)*(24*D*B*U) := by
  constructor <;>
    norm_num [quadraticI3ExplicitEO,quadraticI3ExplicitWord4,quadraticI3ExplicitRead,
      quadraticI3ExplicitStep,quadraticI3ExplicitHead0,quadraticI3ExplicitHead1,mass,Nat.factorial] <;> ring

theorem quadratic_I3_explicit_delta_zero_face (m n l Q2 Lx Lz P F : R) (a b : Pair R) (h : Fin 3→R) :
    let e:=quadraticI3ExplicitEO 0 m n l Q2 Lx Lz P F a b h
    3*e.2.2-m*e.1.2+n*e.1.1=
      72*m*a.z*b.z*(Lz*P)*(2*l*h 1+(Q2-6*l)*(2*h 2)) := by
  have hB:=quadratic_I3_explicit_eo_zero_face 0 m n l Q2 Lx Lz P F a b h
  have hC:=quadratic_I3_explicit_eo_tail_zero_face m n l Q2 Lx Lz P F a b h
  dsimp only
  rw [hB.1,hC.1,hC.2]
  ring

theorem quadratic_I3_explicit_core_Z_zero_face (d m n l Q2 Lx Lz P F : R)
    (a b : Pair R) (forward : Fin 3→R) (V : Fin 6→R) :
    let h:=quadraticI3GradedRearCubic d V
    (quadraticI3ExplicitCoreRow 0 d m n l Q2 Lx Lz P F a b forward V).z=
      72*m^3*a.z*b.z*(Lz*P)*(2*h 2)*(l*h 1+(Q2-3*l)*(2*h 2)) := by
  let h:=quadraticI3GradedRearCubic d V
  let e:=quadraticI3ExplicitEO 0 m n l Q2 Lx Lz P F a b h
  have hE:=quadratic_I3_explicit_eo_zero_face 0 m n l Q2 Lx Lz P F a b h
  have hD:=quadratic_I3_explicit_delta_zero_face m n l Q2 Lx Lz P F a b h
  change quadraticI3ExplicitZTail h (0*m) (m-0*n) m (e.1.1+0*e.1.2)
      (3*e.2.2-m*e.1.2+n*(e.1.1+0*e.1.2))=_
  simp only [zero_mul,sub_zero,add_zero]
  rw [hD,hE.1]
  simp only [quadraticI3ExplicitZTail]
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
