module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0FixedSideProjection
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0PathTangent
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2ClockVFirst
import Mathlib.Algebra.Polynomial.Div

@[expose] public section

/-! Both signed raw cofactor head reads use only the matching
single projected side at its first surviving coefficient. This
is an exact polynomial linkage, with no computed residue. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Euler
open Polynomial SmallProjectiveCubicCut ArchiveQ0.ExteriorPencil.NormalizedColumns
open ArchiveQ0.ExteriorPencil.ConstantColumns (mapColumn normalized_map)
open VerticalCenter0Sparse (exact_clean_center_zero_raw_R01_zero_on_cubic)
open VerticalCenter0Model (centerZeroCubic rawZeroCofactorPath literalZeroRawG)
open VerticalCenter2Pivot (last_columns_relation)
open VerticalCenter0TwoJet SegreProjectedHead
open _root_.RKResearch.Certified.PolynomialRankOneConstantColumns (scale)

variable {R : Type*} [CommRing R]

/-- The supplied center is an exact lifted cubic root, not
the actual moving diagonal. The coefficients r₂,r₃ are frozen
at this center in both projected paths. -/
theorem actual_center_zero_frozen_side_relation [IsDomain R] [CharZero R] (a u : R)
    (clean : u^2=1+2*u) (root : centerZeroCubic u a=0) :
    let r:=archiveRawNormalizedR a u (0:R)
    fixedSideProjection a u 0 (r 2) (r 3)=⟨0,0,0⟩ := by
  obtain ⟨z₀,z₁⟩:=exact_clean_center_zero_raw_R01_zero_on_cubic a u clean root
  exact last_columns_relation (normalized a u (0:R)) z₀ z₁

private theorem raw_column_at_zero (G V : R[X]) (a u : R)
    (ga : G.eval 0=a) (v0 : V.eval 0=0) (i : Fin 4) :
    headCoeff (normalized G (C u) V i) 0=normalized a u 0 i := by
  have h:=normalized_map (evalRingHom (0:R)) G (C u) V i
  simpa only [headCoeff,coeff_zero_eq_eval_zero,mapColumn,coe_evalRingHom,eval_C,ga,v0] using h

private theorem fixed_side_diagonal_factor (a u r s : R)
    (rel : fixedSideProjection a u 0 r s=⟨0,0,0⟩) :
    ∃ W : Segre.Col R[X],fixedSideDiagonal a u r s=scale ((X:R[X])^1) W := by
  have ca : (evalRingHom (0:R)) ((X:R[X])+C a)=a := by
    simp only [coe_evalRingHom,eval_add,eval_X,eval_C,zero_add]
  have h:=fixed_side_projection_map (evalRingHom (0:R)) ((X:R[X])+C a) (C u) 0 (C r) (C s)
  rw [ca,map_zero] at h
  have q : headCoeff (fixedSideDiagonal a u r s) 0=fixedSideProjection a u 0 r s := by
    simpa only [fixedSideDiagonal,headCoeff,coeff_zero_eq_eval_zero,mapColumn,coe_evalRingHom,eval_C]
      using h
  rw [rel] at q
  apply column_shift_of_dvd _ 1
  · simpa only [pow_one] using (X_dvd_iff (f:=(fixedSideDiagonal a u r s).a)).2 (congrArg Segre.Col.a q)
  · simpa only [pow_one] using (X_dvd_iff (f:=(fixedSideDiagonal a u r s).b)).2 (congrArg Segre.Col.b q)
  · simpa only [pow_one] using (X_dvd_iff (f:=(fixedSideDiagonal a u r s).c)).2 (congrArg Segre.Col.c q)

theorem fixed_side_reads_both_cofactor_heads (a u half r s : R)
    (inv : (2:R)*half=1) (rel : fixedSideProjection a u 0 r s=⟨0,0,0⟩) :
    let c:=normalized a u (0:R)
    let p:=headCoeff (fixedSideDiagonal a u r s) 1
    let q:=headCoeff (fixedSideCandidate a u r s) 3
    let G:=twoJetPoint (C a) (X:R[X])
    r*literalZeroRawG u a 0=Segre.det (c 1) p (c 3) ∧
    r*literalZeroRawG u a 1= -Segre.det (c 0) p (c 3) ∧
    r*(rawZeroCofactorPath G u 0).coeff 3=Segre.det (c 1) q (c 3) ∧
    r*(rawZeroCofactorPath G u 1).coeff 3= -Segre.det (c 0) q (c 3) := by
  let G:=twoJetPoint (C a) (X:R[X])
  let d:=normalized ((X:R[X])+C a) (C u) (0:R[X])
  let e:=normalized G (C u) (X:R[X])
  have ga : ((X:R[X])+C a).eval 0=a := by
    simp only [eval_add,eval_X,eval_C,zero_add]
  have ea : G.eval 0=a := by simp [G,twoJetPoint]
  have d0 (i : Fin 4) : headCoeff (d i) 0=normalized a u 0 i :=
    raw_column_at_zero _ _ a u ga eval_zero i
  have e0 (i : Fin 4) : headCoeff (e i) 0=normalized a u 0 i :=
    raw_column_at_zero _ _ a u ea eval_X i
  have rd:=signed_cofactors_of_projected_head 1 r s (d 0) (d 1) (d 2) (d 3)
    (fixed_side_diagonal_factor a u r s rel)
  have re:=signed_cofactors_of_projected_head 3 r s (e 0) (e 1) (e 2) (e 3)
    (fixed_side_candidate_cube a u half r s inv rel)
  dsimp only at rd re ⊢
  rw [d0 0,d0 1,d0 3] at rd
  rw [e0 0,e0 1,e0 3] at re
  exact ⟨rd.1,rd.2,re.1,re.2⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Euler
