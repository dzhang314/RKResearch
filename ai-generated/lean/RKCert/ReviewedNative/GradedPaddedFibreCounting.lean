module

public import RKCert.ReviewedNative.GradedDeterminantFibreMultiplicity
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section
namespace RKResearch.Certified.PaddedProjection
open Polynomial Matrix
variable {K : Type*} [Field K]

/-- Each distinct finite common value on an original vertical fibre
uses at least one unit of determinant multiplicity at that first value.
There is no exact-degree or transverse-intersection hypothesis. -/
theorem common_fibre_power [Infinite K] {f h : (K[X])[X]} (m n : ℕ) (x : K) (s : Finset K)
    (small : s.card≤m+n) (a : (f.map (evalRingHom x)).natDegree≤m)
    (b : (h.map (evalRingHom x)).natDegree≤n)
    (hits : ∀y∈s,(f.map (evalRingHom x)).eval y=0 ∧ (h.map (evalRingHom x)).eval y=0) :
    (X-C x)^s.card∣f.resultant h m n := by
  classical
  apply fibre_pays (sylvester f h m n) x s small
  intro y hy j
  have entry (i : Fin (m+n)) : ((sylvester f h m n) i j).eval x=
      sylvester (f.map (evalRingHom x)) (h.map (evalRingHom x)) m n i j :=
    (congrArg (fun Z=>Z i j) (sylvester_map_map f h m n (evalRingHom x))).symm
  simp_rw [entry]
  exact evaluation_kills a b (hits y hy).1 (hits y hy).2 j

/-- Summing actual fibre cardinalities debits the one determinant's
root multiset, not a postulated independent cap at every first root. -/
theorem total_debit [DecidableEq K] {p : K[X]} (np : p≠0) (f : K→Finset K)
    (h : ∀x,(X-C x)^(f x).card∣p) : (∑x∈p.roots.toFinset,(f x).card)≤p.natDegree := by
  classical
  calc
    _≤∑x∈p.roots.toFinset,p.roots.count x:=by
      apply Finset.sum_le_sum
      intro a _
      rw [Polynomial.count_roots,Polynomial.le_rootMultiplicity_iff np]
      exact h a
    _=p.roots.card:=Multiset.toFinset_sum_count_eq _
    _≤_:=Polynomial.card_roots' p

end RKResearch.Certified.PaddedProjection
