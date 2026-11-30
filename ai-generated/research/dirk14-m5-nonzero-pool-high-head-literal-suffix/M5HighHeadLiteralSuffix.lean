module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5HighHeadLiteralSuffix

open Lean.Grind

private theorem cancelRight {K : Type} [Field K] (a b : K)
    (hs : b≠0) (h : a*b=0) : a=0 := by
  have hu : b*b⁻¹=1 := Field.mul_inv_cancel hs
  calc
    a = (a*b)*b⁻¹ := by grind only
    _ = 0 := by rw [h]; grind only

theorem sameClockWeightsCancel {K : Type} [Field K]
    (y bi bj di dj : K) (hy : y≠0)
    (hi : 6*di=bi*y^3) (hj : 6*dj=bj*y^3) (hd : di+dj=0) :
    bi+bj=0 := by
  have h0 : (((bi+bj)*y)*y)*y=0 := by grind only
  have h1 : ((bi+bj)*y)*y=0 := cancelRight _ _ hy h0
  have h2 : (bi+bj)*y=0 := cancelRight _ _ hy h1
  exact cancelRight _ _ hy h2

theorem secondTapAndDiagonal {K : Type} [Field K]
    (y u d T : K) (hy : y≠0)
    (linear : 2*(y*d+T)=y^2) (quadratic : 3*(y^2*d+u*T)=y^3) :
    6*(y-u)*T=y^3 ∧ 6*(y-u)*d=y*(2*y-3*u) := by
  have ht : 6*(y-u)*T=y^3 := by grind only
  have hz : (6*(y-u)*d-y*(2*y-3*u))*y=0 := by grind only
  have h := cancelRight _ _ hy hz
  exact ⟨ht, by grind only⟩

theorem secondTerminalTap {K : Type} [Field K]
    (y u d T br U B : K) (hne : y-u≠0)
    (tap : 6*(y-u)*T=y^3) (diag : 6*(y-u)*d=y*(2*y-3*u))
    (head : u*U=br*T) (first : B+U+br*d=br*y) :
    6*u*B=br*y*(3*u-y) := by
  have hc : (6*u*B-br*y*(3*u-y))*(y-u)=0 := by grind only
  have h := cancelRight _ _ hne hc
  grind only

theorem fourthDefect {K : Type} [CommRing K]
    (y u d T R : K)
    (linear : 2*(y*d+T)=y^2) (quadratic : 3*(y^2*d+u*T)=y^3)
    (defect : 4*R=4*(y^3*d+u^2*T)-y^4) :
    12*R=y^3*(y-2*u) := by
  calc
    12*R = 3*(4*R) := by grind only
    _ = 3*(4*(y^3*d+u^2*T)-y^4) := by rw [defect]
    _ = (4*(y+u))*(3*(y^2*d+u*T))-(6*u*y)*(2*(y*d+T))-3*y^4 := by
      grind only
    _ = (4*(y+u))*y^3-(6*u*y)*y^2-3*y^4 := by rw [linear,quadratic]
    _ = y^3*(y-2*u) := by grind only

theorem literalIndexDispatch (i r : Nat) (h : max i r=17) (hne : i≠r) :
    (r=17 ∧ i<17) ∨ (i=17 ∧ r<17) := by
  rcases Nat.le_total i r with hir | hri
  · rw [Nat.max_eq_right hir] at h
    exact Or.inl ⟨h, by omega⟩
  · rw [Nat.max_eq_left hri] at h
    exact Or.inr ⟨h, by omega⟩

end RKResearch.DIRK14.M5HighHeadLiteralSuffix

#print axioms RKResearch.DIRK14.M5HighHeadLiteralSuffix.sameClockWeightsCancel
#print axioms RKResearch.DIRK14.M5HighHeadLiteralSuffix.secondTapAndDiagonal
#print axioms RKResearch.DIRK14.M5HighHeadLiteralSuffix.secondTerminalTap
#print axioms RKResearch.DIRK14.M5HighHeadLiteralSuffix.fourthDefect
#print axioms RKResearch.DIRK14.M5HighHeadLiteralSuffix.literalIndexDispatch
