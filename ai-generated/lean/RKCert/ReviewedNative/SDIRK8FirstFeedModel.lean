module

public import RKCert.ReviewedNative.SDIRK8TrueSecondHeight
public import RKCert.ReviewedNative.GradedPathHeightFirstFeedMoment
public import RKCert.ReviewedNative.GradedPathHeightFirstFeedResidual
public import RKCert.ReviewedNative.SDIRK8PhysicalMarkMasks

import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.CubicReads
open ShiftedWords GradedPathHeight GradedPathHeight.Profile GradedPathHeight.Words IntegralWord
open scoped Matrix
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1)→K}

omit [CharZero K] in
theorem shifted_defect (A : Matrix (Fin (s+1)) (Fin (s+1)) K) (g : K) (k : Fin (s+1)) :
    D2 A k=g^2+2*g*shift A g k+2*(edgeMatrix A g *ᵥ shift A g) k-(shift A g k)^2 := by
  have u:=congrFun (shifted_read A g) k
  change (edgeMatrix A g *ᵥ shift A g) k=mat A (nodes A) k-2*g*nodes A k+g^2*1 at u
  have t : shift A g k=nodes A k-g*1:=rfl
  rw [quadratic_column,t]
  change 2*mat A (nodes A) k-(nodes A k)^2=_
  linear_combination -2*u

/-- The physical feed occurs in both a true degree-three row equation and a
grade-seven weighted moment. Multiplying the two equations eliminates it;
the feed coefficient, the marked word and the initial slope may be zero. -/
theorem feed_eliminated (o : HasOrder 8 A b) (width : s+1≤10) (low : A.IsLowerTriangular)
    (g : K) (nz : g≠0) (hd : ∀ i,A i i=g) (short : ∀ q,¬Steps (edgeMatrix A g) b 8 q)
    {z j i : Fin (s+1)} (source : (forwardProfile short).Alone 0 z)
    (head : (forwardProfile short).Alone 1 j) (next : (forwardProfile short).Alone 2 i) :
    let t:=nodes A j-g
    g^2*(3*t-2*g)*oneRead (edgeMatrix A g) (nodes A) b 1 (nodes A j)-
      (4*t*g^2-(g^2+2*g*t-t^2)*(2*g-t))*(b ⬝ᵥ fw (edgeMatrix A g) 7 1)=0 := by
  let D:=forwardProfile short
  let N:=edgeMatrix A g
  let h:=shift A g
  let t:=nodes A j-g
  have hc (k : Fin (s+1)) : h k=nodes A k-g:=by change nodes A k-g*1=_;rw [mul_one]
  have h1 : N *ᵥ (1:Fin (s+1)→K)=h:=(shift_is_first_power A g).symm
  have early : h j≠0:=by
    rw [← h1]
    exact D.singleton_first_shift source head.1 head.2.1
      (by
        have a : Arrives N (D.level j) j:=incoming_attained 7 j
        rw [head.2.1] at a
        exact a)
  have nt : t≠0:=(hc j).symm.trans_ne early
  have cut : D.Col 1 h:=by
    rw [← h1]
    simpa only [pow_one] using D.col_power (D.all_col (1:Fin (s+1)→K)) 1
  have twice:=second_clock_twice o width low g nz hd short source head next.1 next.2.1
  obtain ⟨y,_,_,law⟩:=(physical_identities o width low g nz hd).1
  have row (k : Fin (s+1)) : g^2*h k*D2 A k=firstQuadratic g (nodes A y)*(N *ᵥ D2 A) k:=by
    have given:=congrFun law k
    change g^2*(nodes A k*D2 A k-g*D2 A k)=firstQuadratic g (nodes A y)*(mat A (D2 A) k-g*D2 A k) at given
    rw [hc]
    have act:=congrFun (edge_apply A g (D2 A)) k
    change (N *ᵥ D2 A) k=mat A (D2 A) k-g*D2 A k at act
    rw [act]
    linear_combination given
  have res:=D.first_feed_residual head next.1 next.2.1 g _ nz early cut h1 (shifted_defect A g)
    row (by simpa only [hc] using twice)
  rw [hc] at res
  have moment:=D.first_feed_moment head next g (fun k=>by
    change nodes A k-g=(N^1 *ᵥ 1) k
    rw [pow_one,h1,hc]) twice
  change N i j*(4*t*g^2-(g^2+2*g*t-t^2)*(2*g-t))=2*g^2*t*(3*t-2*g) at res
  change N i j*oneRead N (nodes A) b 1 (nodes A j)=2*t*(b ⬝ᵥ fw N 7 1) at moment
  change g^2*(3*t-2*g)*oneRead N (nodes A) b 1 (nodes A j)-
    (4*t*g^2-(g^2+2*g*t-t^2)*(2*g-t))*(b ⬝ᵥ fw N 7 1)=0
  apply mul_left_cancel₀ (mul_ne_zero (show (2:K)≠0 by norm_num) nt)
  linear_combination
    (4*t*g^2-(g^2+2*g*t-t^2)*(2*g-t))*moment-oneRead N (nodes A) b 1 (nodes A j)*res

def liveCubic {R : Type*} [CommRing R] (g x : R) :=
  let t:=x-g
  g^2*(3*t-2*g)*v1 g 1 ⟨x,1⟩-(4*t*g^2-(g^2+2*g*t-t^2)*(2*g-t))*v0 g

/-- Integral polynomial in the common diagonal and the original physical
height-one clock, with no affine or projective rank assumption. -/
theorem first_feed_model (o : HasOrder 8 A b) (width : s+1≤10) (low : A.IsLowerTriangular)
    (g : K) (nz : g≠0) (hd : ∀ i,A i i=g) (short : ∀ q,¬Steps (edgeMatrix A g) b 8 q)
    {z j i : Fin (s+1)} (source : (forwardProfile short).Alone 0 z)
    (first : (forwardProfile short).Alone 1 j) (next : (forwardProfile short).Alone 2 i) :
    liveCubic g (nodes A j)=0 := by
  have trueEq:=feed_eliminated o width low g nz hd short source first next
  dsimp only at trueEq
  rw [true_single o g (by decide : 1≤6),true_tall o g (by decide : 7≤7)] at trueEq
  unfold liveCubic
  rw [← mask1_0,← mask0_0]
  change g^2*(3*(nodes A j-g)-2*g)*(40320*model (oneProg g 1 (nodes A j)) 1)-
    (4*(nodes A j-g)*g^2-(g^2+2*g*(nodes A j-g)-(nodes A j-g)^2)*(2*g-(nodes A j-g)))*
    (40320*model (List.replicate 7 (.hop g)) 1)=0
  linear_combination 40320*trueEq

end RKResearch.Certified.Graded.CubicReads
