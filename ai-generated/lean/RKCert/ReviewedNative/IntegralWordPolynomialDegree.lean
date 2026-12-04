module

public import RKCert.ReviewedNative.GradedIntegralWord
public import Mathlib.Algebra.Polynomial.Degree.Defs

@[expose] public section

/-! Each extra mark adds its homogeneous coordinate bound;
a hop adds the bound on the diagonal. This ledger does not
require a domain, a monic polynomial, or any regularity of the word. -/
namespace RKResearch.Certified.Graded.IntegralWord
open SmallProjectiveCubicCut Polynomial

variable {R : Type*} [CommRing R]

def markDegree (p : Pair R[X]) : ℕ := max p.x.natDegree p.z.natDegree

def letterDegree (hop : ℕ) : Option (Pair R[X])→ℕ
  | none => hop
  | some p => markDegree p

def wordDegree (hop : ℕ) : List (Option (Pair R[X]))→ℕ
  | [] => 0
  | p::w => letterDegree hop p+wordDegree hop w

theorem wordDegree_append (hop : ℕ) (w z : List (Option (Pair R[X]))) :
    wordDegree hop (w++z)=wordDegree hop w+wordDegree hop z := by
  induction w with
  | nil => simp [wordDegree]
  | cons p w ih => simp only [List.cons_append,wordDegree,ih,Nat.add_assoc]

theorem flow_natDegree_le (g : R[X]) (hop : ℕ) (hg : g.natDegree≤hop)
    (w : List (Option (Pair R[X]))) (j : ℕ) :
    (flow g w j).natDegree≤wordDegree hop w := by
  induction w generalizing j with
  | nil => simp only [flow,wordDegree,natDegree_natCast,le_refl]
  | cons head w ih =>
    cases head with
    | none =>
      change (flow g w (j+1)-g*flow g w j).natDegree≤hop+wordDegree hop w
      have h : (flow g w (j+1)).natDegree≤hop+wordDegree hop w :=
        (ih (j+1)).trans (by omega)
      simpa only [max_self] using natDegree_sub_le_of_le h
        (natDegree_mul_le_of_le hg (ih j))
    | some p =>
      change ((((j+1:ℕ):R[X])*p.z)*flow g w (j+1)-p.x*flow g w j).natDegree≤
        markDegree p+wordDegree hop w
      have hx : p.x.natDegree≤markDegree p := le_max_left _ _
      have hz : p.z.natDegree≤markDegree p := le_max_right _ _
      have hj : (((j+1:ℕ):R[X])).natDegree≤0 := (natDegree_natCast _).le
      have hp : ((((j+1:ℕ):R[X])*p.z)).natDegree≤markDegree p := by
        simpa only [zero_add] using natDegree_mul_le_of_le hj hz
      simpa only [max_self] using natDegree_sub_le_of_le
        (natDegree_mul_le_of_le hp (ih (j+1))) (natDegree_mul_le_of_le hx (ih j))

end RKResearch.Certified.Graded.IntegralWord
