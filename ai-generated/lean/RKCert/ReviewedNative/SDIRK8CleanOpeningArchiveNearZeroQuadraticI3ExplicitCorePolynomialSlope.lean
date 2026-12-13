module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ExplicitCoreZSlopeMap
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ExplicitTimeMap
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ExplicitTimeMap

@[expose] public section

/-! The coefficient of time one comprises the variation of the
time-zero head with live parameters plus the constant of the
explicit-time slope. Nothing differentiates a tape by assertion. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open Polynomial SmallProjectiveCubicCut
open VerticalHistorical (I38JetQuotient i38JetMk i38_jet_mk_nil i38_jet_mk_eq_iff)

theorem quadratic_I3_explicit_Z_coeff_one {K : Type*} [CommRing K]
    (d m n l Q2 Lx Lz P F : K[X]) (a b : Pair K[X]) (forward : Fin 3→K[X]) (V : Fin 6→K[X]) :
    let r:=fun t=>quadraticI3ExplicitCoreRow t d m n l Q2 Lx Lz P F a b forward V
    let h:=quadraticI3GradedRearCubic d V
    (r X).z.coeff 1=(r 0).z.coeff 1+(quadraticI3ExplicitZSlope m n l Q2 Lx Lz P F a b h).coeff 0 := by
  let f:=i38JetMk K 1
  let r:=fun t=>quadraticI3ExplicitCoreRow t d m n l Q2 Lx Lz P F a b forward V
  let r':=fun t=>quadraticI3ExplicitCoreRow t (f d) (f m) (f n) (f l) (f Q2) (f Lx) (f Lz)
    (f P) (f F) (archiveMapPair f a) (archiveMapPair f b) (fun j=>f (forward j)) (fun j=>f (V j))
  let h:=quadraticI3GradedRearCubic d V
  let h':=quadraticI3GradedRearCubic (f d) (fun j=>f (V j))
  let S:=quadraticI3ExplicitZSlope m n l Q2 Lx Lz P F a b h
  let S':=quadraticI3ExplicitZSlope (f m) (f n) (f l) (f Q2) (f Lx) (f Lz) (f P) (f F)
    (archiveMapPair f a) (archiveMapPair f b) h'
  have er (t : K[X]) : f (r t).z=(r' (f t)).z := by
    have e:=congrArg (fun p : Pair (I38JetQuotient K 1)=>p.z)
      (quadratic_I3_explicit_core_row_map f t d m n l Q2 Lx Lz P F a b forward V)
    change f (r t).z=(r' (f t)).z at e
    exact e
  have eS : f S=S' := by
    change f (quadraticI3ExplicitZSlope m n l Q2 Lx Lz P F a b h)=
      quadraticI3ExplicitZSlope (f m) (f n) (f l) (f Q2) (f Lx) (f Lz) (f P) (f F)
        (archiveMapPair f a) (archiveMapPair f b) h'
    rw [quadratic_I3_explicit_Z_slope_map]
    rw [show (fun j=>f (h j))=h' from i3_explicit_cubic_map f d V]
  have eq : f (r (X:K[X])).z=f ((r 0).z+X*S) := by
    rw [map_add,map_mul,er,er,eS,map_zero]
    exact quadratic_I3_explicit_Z_two_time (f X) (f d) (f m) (f n) (f l) (f Q2) (f Lx) (f Lz)
      (f P) (f F) (i38_jet_mk_nil (K:=K) 1) (archiveMapPair f a) (archiveMapPair f b)
      (fun j=>f (forward j)) (fun j=>f (V j))
  have hd := (i38_jet_mk_eq_iff (n:=1) _ _).mp eq
  have z := X_pow_dvd_iff.mp hd 1 (by decide)
  rw [coeff_sub,coeff_add,coeff_X_mul] at z
  exact sub_eq_zero.mp z

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
