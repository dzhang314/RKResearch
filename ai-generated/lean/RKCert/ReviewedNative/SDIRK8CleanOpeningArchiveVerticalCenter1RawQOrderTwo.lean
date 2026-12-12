module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1CofactorFirstPath
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveRawReducedMap
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveRawReducedMap
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! All four stock raw reduced cofactors contain two copies of the
formal puncture. R0 and R1 use the exact first-path cancellation;
the other two use the literal double rear guard, before undoing
the weighted triangular shift. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
open Polynomial ArchiveQ0 ArchiveQ0.ExteriorPencil.ReducedDeck
open VerticalCenter1Model (centerOneCubic center_one_cofactor_first_path_Xsq)
open _root_.RKResearch.Certified.PolynomialFourColumnGuard (residualCofactors undo)

variable {R S : Type*} [CommRing R] [CommRing S]

def centerOneRawReducedQ (g u v : R) : Fin 4→R :=
  reducedCofactors g u v (archiveRawNormalizedR g u v)

theorem center_one_raw_reduced_q_map (f : R→+*S) (g u v : R) (i : Fin 4) :
    f (centerOneRawReducedQ g u v i)=centerOneRawReducedQ (f g) (f u) (f v) i := by
  simp only [centerOneRawReducedQ,reduced_cofactors_map,archive_raw_normalized_R_map]

private theorem rear_guard_Xsq (V : R[X]) (v₀ : V.coeff 0=1) :
    (X:R[X])^2∣rearGuard V := by
  have zero : (V-(1:R[X])).coeff 0=0 := by simp only [coeff_sub,Polynomial.coeff_one_zero,v₀,sub_self]
  obtain ⟨k,hk⟩:=X_dvd_iff.mpr zero
  refine ⟨V^3*k^2*(V-2),?_⟩
  rw [rearGuard,hk]
  ring

theorem center_one_raw_reduced_q_first_path_Xsq [IsDomain R] [CharZero R] (u a : R) (G V : R[X])
    (clean : u^2=1+2*u) (root : centerOneCubic u a=0)
    (g₀ : G.coeff 0=a) (v₀ : V.coeff 0=1) (tangent : G.coeff 1=a^2*V.coeff 1)
    (i : Fin 4) : (X:R[X])^2∣centerOneRawReducedQ G (C u) V i := by
  let r:=archiveRawNormalizedR G (C u) V
  let p:=residualCofactors G (rearGuard (C u)) (rearGuard V) r
  obtain ⟨h₀,h₁⟩:=center_one_cofactor_first_path_Xsq u a G V clean root g₀ v₀ tangent
  have hv:=rear_guard_Xsq V v₀
  have d (j : Fin 4) : (X:R[X])^2∣p j := by
    fin_cases j
    · exact h₀
    · change (X:R[X])^2∣(G*rearGuard (C u))*r 1
      exact h₁.mul_left _
    · change (X:R[X])^2∣(G*rearGuard V)*r 2
      exact (hv.mul_left _).mul_right _
    · change (X:R[X])^2∣((G^2*rearGuard (C u))*rearGuard V)*r 3
      exact (hv.mul_left _).mul_right _
  change (X:R[X])^2∣undo (cut G (C u)) (cut G V) p i
  fin_cases i
  · exact d 0
  · change (X:R[X])^2∣p 1+cut G (C u)*p 0
    exact dvd_add (d 1) ((d 0).mul_left _)
  · change (X:R[X])^2∣p 2+cut G V*p 0
    exact dvd_add (d 2) ((d 0).mul_left _)
  · change (X:R[X])^2∣p 3+cut G V*p 1+cut G (C u)*p 2+(cut G (C u)*cut G V)*p 0
    exact dvd_add (dvd_add (dvd_add (d 3) ((d 1).mul_left _)) ((d 2).mul_left _)) ((d 0).mul_left _)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
