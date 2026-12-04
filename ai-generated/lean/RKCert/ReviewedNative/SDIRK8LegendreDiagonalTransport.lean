module

public import RKCert.ReviewedNative.SDIRK8LegendreDiagonalSemantics
public import RKCert.ReviewedNative.SDIRK8ClockKroneckerTensor

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Expressions
open IntegerPolyRootReplay IntegerPolyRootReplay.DiagonalGrid Interpolation SmallProjectiveCubicCut
open RegularClock.KroneckerSource
variable {K : Type*} [Field K]

def biRead {R : Type*} [CommRing R] (γ u v : R) (b : Bi F) : Bi R :=
  ⟨DiagonalGrid.read γ u v b.zz,DiagonalGrid.read γ u v b.xz,DiagonalGrid.read γ u v b.zx,DiagonalGrid.read γ u v b.xx⟩

theorem row_value (γ u v : K) (a x y : F) (i : Fin 3) :
    biRead γ u v (rowF a x y i)=
      Pencil.row (coefP false (DiagonalGrid.read γ u v a) (DiagonalGrid.read γ u v x))
        (coefD false (DiagonalGrid.read γ u v a) (DiagonalGrid.read γ u v x))
        (coefP true (DiagonalGrid.read γ u v a) (DiagonalGrid.read γ u v y))
        (coefD true (DiagonalGrid.read γ u v a) (DiagonalGrid.read γ u v y)) i := by
  simp only [biRead,rowF,Pencil.row,DiagonalGrid.read,p_value,d_value,lit_value,Int.cast_zero,zero_sub]

theorem rawRows_value {R : Type*} [CommRing R] (γ u v : R) (f r : F) (q : Fin 3→Bi F) :
    DiagonalGrid.read γ u v (rawRows f r q)=Pencil.raw (DiagonalGrid.read γ u v f)
      (DiagonalGrid.read γ u v r) (biRead γ u v (q 0)) (biRead γ u v (q 1)) (biRead γ u v (q 2)) := by
  simp only [rawRows,detF,DiagonalGrid.read,lit_value,Int.cast_zero,zero_sub,power_value,
    Pencil.raw,Segre.minor0,Segre.minor1,Segre.minor2,Segre.minor3,Segre.det,Segre.get,biRead]

theorem physical_value (γ u v : K) : DiagonalGrid.read γ u v left=rawCofactor γ u v := by
  simp only [left,cofactorF,rawRows_value,row_value,mass_value,diagonal_value,DiagonalGrid.read,rawCofactor]

theorem guard_value (γ u v : K) (t : F) :
    DiagonalGrid.read γ u v (guardF t)=guard (DiagonalGrid.read γ u v t) := by
  simp only [guardF,guard,DiagonalGrid.read,power_value,beta_value,cubic_value,feed_value]

theorem nested_value {R : Type*} [CommRing R] (γ u v : R) (x : F) (p : List F) :
    DiagonalGrid.read γ u v (nested x p)=horner (DiagonalGrid.read γ u v x) (p.map (DiagonalGrid.read γ u v)) := by
  induction p with
  | nil=>simp only [nested,lit_value,Int.cast_zero,List.map_nil,horner]
  | cons a q ih=>simp only [nested,DiagonalGrid.read,List.map_cons,ih,horner]

theorem tensor_value {R : Type*} [CommRing R] (γ u v : R) (p : List (List ZP)) :
    DiagonalGrid.read γ u v (tensorF .u .v p)=tensorValue γ (u+v) (u*v) p := by
  simp only [tensorF,tensorValue,nested_value,DiagonalGrid.read,List.map_map,Function.comp_def]

theorem target_value (γ u v : K) (p : List (List ZP)) :
    DiagonalGrid.read γ u v (right p)=1024*γ^6*(u-v)*guard u*guard v*tensorValue γ (u+v) (u*v) p := by
  simp only [right,factorF,DiagonalGrid.read,guard_value,tensor_value,power_value,diagonal_value,
    lit_value,Int.cast_ofNat]

end RKResearch.Certified.Graded.DepthNine.Legendre.Expressions
