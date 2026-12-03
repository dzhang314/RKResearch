module

public import RKCert.ReviewedNative.SDIRK8FirstFeedModel
public import RKCert.ReviewedNative.GradedPathTwoDonorRowRead
public import RKCert.ReviewedNative.GradedOrderEightDistinctStrictRows

import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.CubicReads
open ShiftedWords GradedPathHeight GradedPathHeight.Profile
open scoped Matrix
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1)→K}

def feedCoefficient (g t : K) : K:=4*t*g^2-(g^2+2*g*t-t^2)*(2*g-t)

theorem locked_scalar {g t v : K} (ng : g≠0) (nt : t≠0)
    (read : v*feedCoefficient g t=2*g^2*t*(3*t-2*g)) : feedCoefficient g t≠0 := by
  intro bad
  rw [bad,mul_zero] at read
  have forced : 3*t-2*g=0:=(mul_eq_zero.mp read.symm).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ ng)) nt)
  have control : 27*feedCoefficient g t=4*g^3:=by
    unfold feedCoefficient
    linear_combination (-9*t^2+30*g*t+29*g^2)*forced
  rw [bad,mul_zero] at control
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ ng) control.symm

theorem physical_second_feed {H : ℕ} (o : HasOrder 8 A b) (w : s+1≤10) (lo : A.IsLowerTriangular)
    (g : K) (nz : g≠0) (hd : ∀k,A k k=g) (no : ∀q,¬Steps (edgeMatrix A g) b (H+1) q)
    {z j i : Fin (s+1)} (source : (forwardProfile no).Alone 0 z) (head : (forwardProfile no).Alone 1 j)
    (ai : (forwardProfile no).active i) (li : (forwardProfile no).level i=2) :
    let t:=nodes A j-g
    t≠0 ∧ nodes A i-g=2*t ∧
      edgeMatrix A g i j*feedCoefficient g t=2*g^2*t*(3*t-2*g) := by
  let D:=forwardProfile no
  let N:=edgeMatrix A g
  let h:=shift A g
  have hc (k : Fin (s+1)) : h k=nodes A k-g:=by change nodes A k-g*1=_;rw [mul_one]
  have h1 : N *ᵥ (1:Fin (s+1)→K)=h:=(shift_is_first_power A g).symm
  have early : h j≠0:=by
    rw [←h1]
    apply D.singleton_first_shift source head.1 head.2.1
    have a : Arrives N (D.level j) j:=incoming_attained H j
    rwa [head.2.1] at a
  have cut : D.Col 1 h:=by
    rw [←h1]
    simpa only [pow_one] using D.col_power (D.all_col (1:Fin (s+1)→K)) 1
  have twice:=second_clock_twice o w lo g nz hd no source head ai li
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
    row (by simpa only [hc] using twice)
  rw [hc] at res
  exact ⟨(hc j).symm.trans_ne early,twice,res⟩

theorem singleton_second_rows {H : ℕ} (o : HasOrder 8 A b) (w : s+1≤10) (lo : A.IsLowerTriangular)
    (g : K) (nz : g≠0) (hd : ∀k,A k k=g) (no : ∀q,¬Steps (edgeMatrix A g) b (H+1) q)
    {z j i q : Fin (s+1)} (src : (forwardProfile no).Alone 0 z) (h : (forwardProfile no).Alone 1 j)
    (ai : (forwardProfile no).active i) (li : (forwardProfile no).level i=2)
    (aq : (forwardProfile no).active q) (lq : (forwardProfile no).level q=2) : i=q := by
  obtain ⟨nt,ci,a⟩:=physical_second_feed o w lo g nz hd no src h ai li
  obtain ⟨_,cq,eq⟩:=physical_second_feed o w lo g nz hd no src h aq lq
  have feed:=(mul_right_cancel₀ (locked_scalar nz nt a)) (a.trans eq.symm)
  have sum : (edgeMatrix A g *ᵥ 1) i=(edgeMatrix A g *ᵥ 1) q:=by
    rw [←shift_is_first_power]
    change nodes A i-g*1=nodes A q-g*1
    simpa only [mul_one] using ci.trans cq.symm
  by_contra diff
  exact strict_rows_distinct o w lo g nz hd diff (equal_two_donor_rows src h ai li aq lq sum feed)

end RKResearch.Certified.Graded.CubicReads
