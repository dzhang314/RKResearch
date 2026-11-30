module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5HighHeadLocalEscape

open Lean.Grind

/-- The three zero weighted Z pairings give the actual first four
    moments without assuming that the mixed vector is in the trace. -/
theorem twoPointThroughFour {K : Type} [CommRing K]
    (p beta m1 m2 m3 m4 : K)
    (h1 : m1=p*beta) (h2 : m2=p*m1) (h3 : m3=p*m2)
    (h4 : m4-2*p*m3+p*p*m2=0) :
    m1=p*beta ∧ m2=p^2*beta ∧ m3=p^3*beta ∧ m4=p^4*beta := by
  grind only

private theorem rightCancelZero {K : Type} [Field K]
    (a b : K) (hb : b ≠ 0) (h : a*b=0) : a=0 := by
  have hu : b*b⁻¹=1 := Field.mul_inv_cancel hb
  calc
    a = (a*b)*b⁻¹ := by grind only
    _ = 0 := by rw [h]; grind only

/-- A three-value hull and its degree-four shift force both target
    values. Neither coefficient is required to be positive. -/
theorem twoHullZeros {K : Type} [Field K] (p B0 BP r0 rp : K)
    (hn : p≠0) (h0 : B0≠0) (hp : BP≠0)
    (base : B0*r0+BP*rp=0) (shift : BP*p*rp=0) :
    r0=0 ∧ rp=0 := by
  have u : (p*rp)*BP=0 := by grind only
  have v : p*rp=0 := rightCancelZero _ _ hp u
  have w : rp*p=0 := by grind only
  have hpr : rp=0 := rightCancelZero _ _ hn w
  have re : r0*B0=0 := by grind only
  exact ⟨rightCancelZero _ _ h0 re,hpr⟩

/-- Unit, actual matrix advance, and pointwise product generate all
    elementary tree-stage expressions. -/
inductive StageExpr where
  | unit
  | advance (arg : StageExpr)
  | mul (left right : StageExpr)

def StageExpr.eval {I K : Type} [CommRing K]
    (T : (I → K) → I → K) : StageExpr → I → K
  | .unit => fun _ => 1
  | .advance e => T (e.eval T)
  | .mul e f => fun i => e.eval T i * f.eval T i

theorem invariantDuplicateClosure {I K : Type} [CommRing K]
    (T : (I → K) → I → K) (i j : I)
    (closure : ∀ x : I → K, x i=x j → T x i=T x j)
    (e : StageExpr) : e.eval T i=e.eval T j := by
  induction e with
  | unit => rfl
  | advance e h => exact closure _ h
  | mul e f he hf => simp only [StageExpr.eval, he, hf]

/-- An actual separating elementary column rules out a pure advance
    of the duplicate difference. No affine-shape rank alone suffices. -/
theorem nonzeroUpgrade {I K : Type} [CommRing K]
    (T : (I → K) → I → K) (i j : I) (ρ σ : K) (m : (I → K) → K)
    (rowDifference : ∀ x, T x i-T x j=ρ*m x+σ*(x i-x j))
    (separation : ∃ e : StageExpr, e.eval T i ≠ e.eval T j) :
    ρ≠0 := by
  intro hr
  have hclosure : ∀ x : I → K, x i=x j → T x i=T x j := by
    intro x hx
    have h := rowDifference x
    grind only
  obtain ⟨e,he⟩ := separation
  exact he (invariantDuplicateClosure T i j hclosure e)

theorem laterTapZero {K : Type} [Field K]
    (ρ σ m d row : K) (hp : ρ≠0) (hd : d=0)
    (later : row=0) (adv : row=ρ*m+σ*d) :
    m=0 := by
  have hr : m*ρ=0 := by grind only
  exact rightCancelZero _ _ hp hr

/-- At a first weighted reverse proper row with no cubic defect the
    two paid primitive equations are inconsistent. -/
theorem firstWeightedRowConflicts {K : Type} [Field K]
    (a y b : K) (hy : y≠0) (hb : b≠0)
    (two : 2*a*y*b=y*y*b) (three : 3*a*y*y*b=y*y*y*b) :
    False := by
  have hprod : (y*y*y)*b=0 := by
    calc
      (y*y*y)*b = (3*y)*(y*y*b)-2*(y*y*y*b) := by grind only
      _ = (3*y)*(2*a*y*b)-2*(3*a*y*y*b) := by rw [←two, ←three]
      _ = 0 := by grind only
  have hh : ((y*y)*y)=0 := rightCancelZero _ _ hb hprod
  have hhh : y*y=0 := rightCancelZero _ _ hy hh
  exact hy (rightCancelZero _ _ hy hhh)

theorem firstWeightedDefect {K : Type} [CommRing K]
    (a y b d : K) (two : 2*a*y*b=y*y*b)
    (defect : 3*d=3*a*y*y*b-y*y*y*b) :
    6*d=y*y*y*b := by
  calc
    6*d = 2*(3*d) := by grind only
    _ = 2*(3*a*y*y*b-y*y*y*b) := by rw [defect]
    _ = (3*y)*(2*a*y*b)-2*(y*y*y*b) := by grind only
    _ = (3*y)*(y*y*b)-2*(y*y*y*b) := by rw [two]
    _ = y*y*y*b := by grind only

end RKResearch.DIRK14.M5HighHeadLocalEscape

#print axioms RKResearch.DIRK14.M5HighHeadLocalEscape.twoPointThroughFour
#print axioms RKResearch.DIRK14.M5HighHeadLocalEscape.twoHullZeros
#print axioms RKResearch.DIRK14.M5HighHeadLocalEscape.nonzeroUpgrade
#print axioms RKResearch.DIRK14.M5HighHeadLocalEscape.laterTapZero
#print axioms RKResearch.DIRK14.M5HighHeadLocalEscape.firstWeightedRowConflicts
#print axioms RKResearch.DIRK14.M5HighHeadLocalEscape.firstWeightedDefect
