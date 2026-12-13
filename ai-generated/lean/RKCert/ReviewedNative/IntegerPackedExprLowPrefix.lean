module

public import RKCert.ReviewedNative.IntegerPackedExprEquality
import Mathlib.Algebra.GroupWithZero.Divisibility
import Mathlib.Algebra.Ring.Divisibility.Basic
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! A low-slot packed check needs no guessed high part. Exact integer
divisibility and a signed norm bound are both checked. -/
namespace RKResearch.Certified.IntegerPolyRootReplay.Packing

private theorem eval_has_low_factor {R : Type*} [CommRing R] (t : R) {B : ℕ}
    (n : ℕ) (p : ZP) (small : norm p<B)
    (packed : (B:ℤ)^n∣eval p (B:ℤ)) :
    eval p t=t^n*eval (p.drop n) t := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    cases p with
    | nil => simp [eval]
    | cons a p =>
      change a.natAbs+norm p<B at small
      have hp : norm p<B := by omega
      have hb : B≠0 := Nat.ne_of_gt (Nat.zero_lt_of_lt hp)
      have hz : (B:ℤ)≠0 := Nat.cast_ne_zero.mpr hb
      have hB : (B:ℤ)∣(B:ℤ)^(n+1) := by
        rw [pow_succ']
        exact dvd_mul_right _ _
      change (B:ℤ)^(n+1)∣a+(B:ℤ)*eval p (B:ℤ) at packed
      have haDvd : (B:ℤ)∣a := by
        have h := dvd_sub (dvd_trans hB packed) (dvd_mul_right (B:ℤ) (eval p (B:ℤ)))
        simpa only [add_sub_cancel_right] using h
      have ha : a=0 := by
        obtain ⟨c, hc⟩:=haDvd
        by_contra hn
        have cn : c≠0 := by
          intro h
          apply hn
          simpa only [h,mul_zero] using hc
        have ae : a.natAbs=B*c.natAbs := by
          rw [hc,Int.natAbs_mul,Int.natAbs_natCast]
        have hle : B≤a.natAbs := by
          rw [ae]
          exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr cn)
        omega
      rw [ha,zero_add,pow_succ'] at packed
      have pt : (B:ℤ)^n∣eval p (B:ℤ) := (mul_dvd_mul_iff_left hz).mp packed
      change eval (a::p) t=t^(n+1)*eval (p.drop n) t
      rw [eval,ha,Int.cast_zero,zero_add,ih p hp pt,pow_succ',mul_assoc]

def lowEqualCheck (B n : ℕ) (p : Expr) (r : ZP) : Bool :=
  decide ((read (B:ℤ) p-eval r (B:ℤ)) % ((B:ℤ)^n) = 0) && decide (bound p+norm r<B)

theorem read_of_low_packed {R : Type*} [CommRing R] (t : R) {B n : ℕ} {p : Expr} {r : ZP}
    (nil : t^n=0) (checked : lowEqualCheck B n p r=true) :
    read t p=eval r t := by
  have h := Bool.and_eq_true_iff.mp checked
  have modzero : (read (B:ℤ) p-eval r (B:ℤ))%((B:ℤ)^n)=0 := of_decide_eq_true h.1
  have small : bound p+norm r<B := of_decide_eq_true h.2
  have normSmall : norm (sub (data p) r)<B :=
    Nat.lt_of_le_of_lt (Nat.le_trans (norm_sub (data p) r) (Nat.add_le_add_right (data_bound p) _)) small
  have packed : (B:ℤ)^n∣eval (sub (data p) r) (B:ℤ) := by
    rw [eval_sub,data_eval,Int.dvd_iff_emod_eq_zero]
    exact modzero
  have e := eval_has_low_factor t n (sub (data p) r) normSmall packed
  rwa [nil,zero_mul,eval_sub,data_eval,sub_eq_zero] at e

end RKResearch.Certified.IntegerPolyRootReplay.Packing
