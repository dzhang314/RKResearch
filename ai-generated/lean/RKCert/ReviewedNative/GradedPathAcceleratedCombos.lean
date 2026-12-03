module

public import RKCert.ReviewedNative.GradedPathHeightWindows
public import Mathlib.Algebra.Field.Basic

@[expose] public section
namespace RKResearch.Certified.GradedPathHeight.Profile
variable {I K : Type*} [Field K] {N : Matrix I I K} {b : I→K} {H : ℕ}
variable (D : Profile N b H)

def combination (r s : K) (x y : I→K) := fun i=>r*x i-s*y i

theorem advance_col {a : ℕ} {j : I} (one : D.Alone a j) {x y : I→K}
    (hx : D.Col a x) (hy : D.Col a y) {r s : K} (hit : r*x j=s*y j) :
    D.Col (a+1) (combination r s x y) := by
  intro i ai non
  change r*x i-s*y i≠0 at non
  by_contra! small
  by_cases e : D.level i=a
  · rw [one.2.2 i ai e,hit,sub_self] at non
    exact non rfl
  · have zx : x i=0:=by by_contra nz;have := hx i ai nz;omega
    have zy : y i=0:=by by_contra nz;have := hy i ai nz;omega
    exact non (by rw [zx,zy,mul_zero,mul_zero,sub_self])

theorem advance_row {a : ℕ} {j : I} (one : D.Alone (a+1) j) {x y : I→K}
    (hx : D.Row (a+1) x) (hy : D.Row (a+1) y) {r s : K} (hit : r*x j=s*y j) :
    D.Row a (combination r s x y) := by
  intro i non
  change r*x i-s*y i≠0 at non
  have some : x i≠0 ∨ y i≠0:=by by_contra! zero;exact non (by rw [zero.1,zero.2,mul_zero,mul_zero,sub_self])
  obtain ⟨ai,le⟩:=some.elim (hx i) (hy i)
  refine ⟨ai,?_⟩
  by_contra! hi
  rw [one.2.2 i ai (by omega),hit,sub_self] at non
  exact non rfl

end RKResearch.Certified.GradedPathHeight.Profile
