module

public import RKCert.ReviewedNative.SDIRK8SecondFeedLocked
import Mathlib.Tactic.LinearCombination

@[expose] public section
/-! The first two true edges can be read in any fixed admissible cover
with their singleton donors. It is not necessary for all of that
cover's levels to be the true incoming heights. -/
namespace RKResearch.Certified.Graded.CubicReads
open ShiftedWords GradedPathHeight GradedPathHeight.Profile
open scoped Matrix
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1)→K}
theorem fixed_second_feed {H : ℕ} (o : HasOrder 8 A b) (w : s+1≤10) (lo : A.IsLowerTriangular)
    (g : K) (nz : g≠0) (hd : ∀k,A k k=g) (D : Profile (edgeMatrix A g) b H)
    {z j i : Fin (s+1)} (source : D.Alone 0 z) (head : D.Alone 1 j)
    (ai : D.active i) (li : D.level i=2)
    (arr1 : Arrives (edgeMatrix A g) 1 j) (arr2 : Arrives (edgeMatrix A g) 2 i) :
    let t:=nodes A j-g
    t≠0 ∧ nodes A i-g=2*t ∧
      edgeMatrix A g i j*feedCoefficient g t=2*g^2*t*(3*t-2*g) := by
  let N:=edgeMatrix A g
  let h:=shift A g
  have hc (k : Fin (s+1)) : h k=nodes A k-g:=by change nodes A k-g*1=_;rw [mul_one]
  have h1 : N *ᵥ (1:Fin (s+1)→K)=h:=(shift_is_first_power A g).symm
  have early : h j≠0:=by
    rw [←h1]
    exact D.singleton_first_shift source head.1 head.2.1 arr1
  have cut : D.Col 1 h:=by
    rw [←h1]
    simpa only [pow_one] using D.col_power (D.all_col (1:Fin (s+1)→K)) 1
  have law0:=congrFun (recenter A g (physical_identities o w lo g nz hd).2) i
  have twice : h i=2*h j:=D.next_clock_is_twice head ai li arr2 cut early law0
  obtain ⟨y,_,_,law⟩:=(physical_identities o w lo g nz hd).1
  have row (k : Fin (s+1)) : g^2*h k*D2 A k=firstQuadratic g (nodes A y)*(N *ᵥ D2 A) k:=by
    have given:=congrFun law k
    change g^2*(nodes A k*D2 A k-g*D2 A k)=firstQuadratic g (nodes A y)*(mat A (D2 A) k-g*D2 A k) at given
    rw [hc]
    have act:=congrFun (edge_apply A g (D2 A)) k
    change (N *ᵥ D2 A) k=mat A (D2 A) k-g*D2 A k at act
    rw [act]
    linear_combination given
  have res:=D.first_feed_residual head ai li g _ nz early cut h1 (shifted_defect A g)
    row twice
  rw [hc] at res
  exact ⟨(hc j).symm.trans_ne early,by simpa only [hc] using twice,res⟩


end RKResearch.Certified.Graded.CubicReads
