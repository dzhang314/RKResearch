module

public import IntervalSound
public import Precondition
public import ShortTheorem
public import Mathlib.Algebra.BigOperators.Fin
import all Init.Data.Array.Basic
import all Init.Data.Array.Range

@[expose] public section
namespace ERKShort
open Finset
abbrev Coord := Fin 8 → ℝ
noncomputable def pm (i j : Fin 8) : ℝ := ((shortM[i.val]!)[j.val]!:ℝ)/(U:ℝ)
noncomputable def cm (i j : Fin 8) : ℝ := ((rawLeft[i.val]!)[j.val]!:ℝ)
noncomputable def pre : Coord →+ Coord where
  toFun x := fun i => ∑ j,pm i j*x j
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [mul_add,Finset.sum_add_distrib]

/-- A fold/finite sum bridge kept independent of evaluation of its large integer operands. -/
theorem fold_range8 {A : Type*} [AddCommMonoid A] (f : Nat→A) :
    (List.range 8).foldl (fun z j => z+f j) 0 = ∑ i : Fin 8, f i.val := by
  rw [show List.range 8=[0,1,2,3,4,5,6,7] by decide]
  simp only [List.foldl_cons,List.foldl_nil,Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,
    Finset.univ_eq_empty,Finset.sum_empty,add_zero,zero_add]
  abel

theorem inverse_real (i j : Fin 8) : ∑ h,cm i h*pm h j =
    if i=j then ((intScale:ℝ)/U) else 0 := by
  have hi:=of_decide_eq_true (all_int i j)
  change (List.range 8).foldl _ _=if i.val=j.val then intScale else 0 at hi
  rw [fold_range8] at hi
  have hh : ∑ h : Fin 8, ((rawLeft[i.val]!)[h.val]!:ℝ)*((shortM[h.val]!)[j.val]!:ℝ) =
      if i=j then (intScale:ℝ) else 0 := by
    by_cases he : i=j
    · subst j; simp only [if_pos rfl] at hi ⊢; exact_mod_cast hi
    · have hn : i.val≠j.val := fun hv => he (Fin.ext hv)
      rw [if_neg hn] at hi; rw [if_neg he]; exact_mod_cast hi
  simp only [cm,pm,div_eq_mul_inv,←mul_assoc,←Finset.sum_mul,hh]
  split <;> simp [*]

theorem left_restore (z : Coord) (i : Fin 8) :
    ∑ j,cm i j*pre z j=(intScale:ℝ)/U*z i := by
  change ∑ j,cm i j*∑ h,pm j h*z h=_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc ∑ h,∑ j,cm i j*(pm j h*z h)
      = ∑ h,(∑ j,cm i j*pm j h)*z h := by
          apply Finset.sum_congr rfl; intro j _; rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intros; ring
     _ = _ := by simp [inverse_real,ite_mul]
theorem pre_inj : Function.Injective pre := by
  intro x y he
  funext i
  have h : ∑ j,cm i j*pre x j=∑ j,cm i j*pre y j := by rw [he]
  rw [left_restore,left_restore] at h
  have h0 : (intScale:ℝ)≠0 := by exact_mod_cast scale_nonzero
  exact mul_left_cancel₀ (div_ne_zero h0 (ne_of_gt Box.u_pos)) h

theorem dot_bound (f : Nat→Box) (s : Nat→ℝ) (h : ∀ i, i<8 → (f i).bound (s i)) :
    (dot8 f).bound (∑ j : Fin 8, s j.val) := by
  have hh : dot8 f = ((((((((zeroB).add (f 0)).add (f 1)).add (f 2)).add (f 3)).add (f 4)).add (f 5)).add (f 6)).add (f 7) := rfl
  rw [hh,←fold_range8]
  rw [show List.range 8=[0,1,2,3,4,5,6,7] by decide]
  simp only [List.foldl_cons,List.foldl_nil]
  have h0 : zeroB.bound 0 := by simpa [zeroB] using Box.bound_point (0:Int)
  exact Box.bound_add (Box.bound_add (Box.bound_add (Box.bound_add (Box.bound_add (Box.bound_add (Box.bound_add (Box.bound_add (h0) (h 0 (by decide))) (h 1 (by decide))) (h 2 (by decide))) (h 3 (by decide))) (h 4 (by decide))) (h 5 (by decide))) (h 6 (by decide))) (h 7 (by decide))

theorem abs_bound {a : Box} {x : ℝ} (h : a.bound x) : |x| ≤ (a.mag:ℝ)/(U:ℝ) := by
  apply (le_div_iff₀ Box.u_pos).2
  rw [←abs_of_pos Box.u_pos,←abs_mul]
  apply abs_le.mpr
  have lo : -(a.mag:ℝ) ≤ (a.lo:ℝ) := by
    have hu : -a.lo≤((-a.lo).natAbs:Int) := Int.le_natAbs
    have ll : -(a.lo.natAbs:Int)≤a.lo := by simpa using neg_le_neg hu
    have hmag : (a.lo.natAbs:ℝ)≤(a.mag:ℝ) := by exact_mod_cast (Nat.le_max_left a.lo.natAbs a.hi.natAbs)
    exact le_trans (neg_le_neg hmag) (by exact_mod_cast ll)
  have hi : (a.hi:ℝ) ≤ (a.mag:ℝ) := by
    have hh : a.hi≤(a.hi.natAbs:Int) := Int.le_natAbs
    have hmag : (a.hi.natAbs:ℝ)≤(a.mag:ℝ) := by exact_mod_cast (Nat.le_max_right a.lo.natAbs a.hi.natAbs)
    have hr : (a.hi:ℝ)≤((a.hi.natAbs:Int):ℝ) := Int.cast_le.mpr hh
    exact (by simpa only [Int.cast_natCast] using hr : (a.hi:ℝ)≤(a.hi.natAbs:ℝ)) |>.trans hmag
  exact ⟨lo.trans h.1,h.2.trans hi⟩
#print axioms pre_inj
#print axioms dot_bound
end ERKShort
