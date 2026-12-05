module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveSectionMap

@[expose] public section

/-! The triangle cap can track any degree budget, not just
the equal-opening budget 2. A free opposite opening costs 1. -/
namespace RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock
open Polynomial IntegerPolyRootReplay KroneckerSource SymmetricSource

variable {R : Type*} [CommRing R]

theorem nested_degree_cap (a : R[X]) (d : ℕ) (ha : a.natDegree≤d) (t : List R) :
    (horner a (t.map C)).natDegree≤d*(t.length-1) := by
  induction t with
  | nil => simp [horner]
  | cons x t ih =>
    cases t with
    | nil => simp [horner]
    | cons y q =>
      have h := natDegree_add_le_of_le (natDegree_C x).le (natDegree_mul_le_of_le ha ih)
      have len₁ : (y::q).length-1=q.length := by simp
      have len₂ : (x::y::q).length-1=q.length+1 := by simp
      have budget : d+d*q.length=d*(q.length+1) := by
        rw [Nat.mul_succ,Nat.add_comm (d*q.length) d]
      rw [len₂]
      simpa only [List.map_cons,horner,len₁,Nat.zero_max,budget] using h

theorem tensor_degree_cap (g : R) (a b : R[X]) (d : ℕ)
    (ha : a.natDegree≤d) (hb : b.natDegree≤d) (t : List (List ZP)) :
    (tensorValue (C g) a b t).natDegree≤d*triangleDegree t := by
  have col (p : List ZP) :
      (horner a (p.map (fun f=>IntegerPolyRootReplay.eval f (C g)))).natDegree≤d*(p.length-1) := by
    simpa only [List.map_map,Function.comp_def,Kronecker.map_horner,List.length_map] using
      nested_degree_cap a d ha (p.map (fun f=>IntegerPolyRootReplay.eval f g))
  induction t with
  | nil => simp [tensorValue,horner,triangleDegree]
  | cons p t ih =>
    cases t with
    | nil =>
      simpa only [tensorValue,List.map_cons,List.map_nil,horner,mul_zero,add_zero,triangleDegree]
        using col p
    | cons q r =>
      change (horner a (p.map (fun f=>IntegerPolyRootReplay.eval f (C g)))+
        b*tensorValue (C g) a b (q::r)).natDegree≤d*max (p.length-1) (1+triangleDegree (q::r))
      have h : (b*tensorValue (C g) a b (q::r)).natDegree≤d*(1+triangleDegree (q::r)) := by
        simpa only [Nat.mul_add,Nat.mul_one] using natDegree_mul_le_of_le hb ih
      exact natDegree_add_le_of_degree_le
        ((col p).trans (Nat.mul_le_mul_left d (le_max_left _ _)))
        (h.trans (Nat.mul_le_mul_left d (le_max_right _ _)))

end RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock

namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open Polynomial RegularClock RegularClock.KroneckerSource

variable {R : Type*} [CommRing R]

theorem archive_opposite_S_natDegree_le (g u : R) : (archiveOppositeS g u).natDegree≤18 := by
  have x : (X:R[X]).natDegree≤1 := natDegree_X_le
  have a : (C u+X).natDegree≤1 :=
    natDegree_add_le_of_degree_le ((natDegree_C u).le.trans (by decide)) x
  have b : (C u*X).natDegree≤1 := by
    simpa only [zero_add] using natDegree_mul_le_of_le (natDegree_C u).le x
  simpa only [archiveOppositeS,coefficients_triangle,one_mul] using
    FrontClock.tensor_degree_cap g (C u+X) (C u*X) 1 a b SymmetricSource.coefficients

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
