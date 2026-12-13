module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveSectionMap
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! Opposite-opening degree is the tensor triangle degree, not
twice its value as on the equal-opening diagonal. -/
namespace RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock
open Polynomial IntegerPolyRootReplay KroneckerSource

variable {R : Type*} [CommRing R]

private theorem nested_linear_degree (a : R[X]) (ha : a.natDegree ≤ 1) (t : List R) :
    (horner a (t.map C)).natDegree ≤ t.length - 1 := by
  induction t with
  | nil => simp [horner]
  | cons x t ih =>
    cases t with
    | nil => simp [horner]
    | cons y q =>
      have h := natDegree_add_le_of_le (natDegree_C x).le (natDegree_mul_le_of_le ha ih)
      apply h.trans
      simp only [List.length_cons]
      omega

theorem tensor_degree_of_linear_inputs (g : R) (a b : R[X])
    (ha : a.natDegree ≤ 1) (hb : b.natDegree ≤ 1) (t : List (List ZP)) :
    (tensorValue (C g) a b t).natDegree ≤ triangleDegree t := by
  have column (p : List ZP) :
      (horner a (p.map (fun f => IntegerPolyRootReplay.eval f (C g)))).natDegree ≤ p.length - 1 := by
    simpa only [List.map_map,Function.comp_def,Kronecker.map_horner,List.length_map] using
      nested_linear_degree a ha (p.map (fun f => IntegerPolyRootReplay.eval f g))
  induction t with
  | nil => simp [tensorValue,horner,triangleDegree]
  | cons p t ih =>
    cases t with
    | nil =>
      simpa only [tensorValue,List.map_cons,List.map_nil,horner,mul_zero,add_zero,triangleDegree] using
        column p
    | cons q r =>
      change (horner a (p.map (fun f => IntegerPolyRootReplay.eval f (C g))) +
        b * tensorValue (C g) a b (q :: r)).natDegree ≤
        max (p.length - 1) (1 + triangleDegree (q :: r))
      exact natDegree_add_le_of_le (column p) (natDegree_mul_le_of_le hb ih)

end RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock

namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open Polynomial RegularClock RegularClock.KroneckerSource

variable {R : Type*} [CommRing R]

/-- The diagonal and first opening are coefficients; only the
opposite opening is the indeterminate of this bound. -/
theorem archive_opposite_S_natDegree_le_18 (g u : R) : (archiveOppositeS g u).natDegree ≤ 18 := by
  have hX : (X : R[X]).natDegree ≤ 1 := natDegree_X_le
  have hC : (C u : R[X]).natDegree ≤ 0 := (natDegree_C u).le
  have hA : (C u + (X : R[X])).natDegree ≤ 1 := by
    simpa only [Nat.zero_max] using natDegree_add_le_of_le hC hX
  have hB : (C u * (X : R[X])).natDegree ≤ 1 := by
    simpa only [zero_add] using natDegree_mul_le_of_le hC hX
  have h := FrontClock.tensor_degree_of_linear_inputs g (C u + X) (C u * X) hA hB
    SymmetricSource.coefficients
  rwa [coefficients_triangle] at h

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
