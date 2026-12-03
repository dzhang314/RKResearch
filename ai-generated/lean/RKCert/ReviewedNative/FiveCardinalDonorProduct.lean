module

public import RKCert.ReviewedNative.FiveCardinalMassRecovery
import Mathlib.Tactic.Ring

@[expose] public section
/-! Collision-safe fixed subtractions recover the two individual
donor products without recovering an individual quadrature weight. -/
namespace RKResearch.Certified.FiveCardinal
open MomentWindow
variable {K : Type*} [Field K]

def corr (W : ℕ→K) (X Z t v : K) (c inv : Site→K) (i : Site) :=
  c i*Fi X Z i t*fixedRead W X Z t v i*inv i
def H (W : ℕ→K) (K0 K1 X Z t v : K) (c inv : Site→K) :=
  F X Z t*(K1-v*K0)+corr W X Z t v c inv .zero+corr W X Z t v c inv .first+
    corr W X Z t v c inv .second
def residual (W V : ℕ→K) (K0 K1 X Z t v k1 U : K) (c inv : Site→K) :=
  H W K0 K1 X Z t v c inv*(donorRead V X Z v+lambda W V X Z t v k1)-U*(donorRead W X Z v)^2

theorem multiply_ratio {b r u k ik : K} (mass : b*u=k*(b*r)) (unit : k*ik=1) :
    b*r^2=(u*ik)*(b*r) := by
  calc
    _ = (k*ik)*(b*r)*r := by rw [unit,one_mul];ring
    _ = (b*u)*r*ik := by rw [mass];ring
    _ = _ := by ring

variable {X Z t v : K} {m n q : Slot→K} {W V : ℕ→K} {K0 K1 : K}
variable (P : Paid X Z t v m n q W V K0 K1)
include P

theorem fixed_correction (c inv : Site→K) (i : Site) (qi : q (atFixed i)=c i*m (atFixed i))
    (di : inv i*Fi X Z i (label X Z i)=1) :
    corr W X Z t v c inv i= -F X Z t*(label X Z i-v)*q (atFixed i) := by
  have factor : Fi X Z i t*(label X Z i-t)= -F X Z t:=by
    cases i <;> simp only [Fi,outside,hull,label,F,mul_one] <;> ring
  unfold corr
  rw [reported_m P,qi]
  calc
    _ = c i*(Fi X Z i t*(label X Z i-t))*(label X Z i-v)*m (atFixed i)*
      (inv i*Fi X Z i (label X Z i)) := by unfold weight;ring
    _ = _ := by rw [di,factor];ring

theorem donor_square (c inv : Site→K) (qh : ∀ i,q (atFixed i)=c i*m (atFixed i))
    (dh : ∀ i,inv i*Fi X Z i (label X Z i)=1) :
    H W K0 K1 X Z t v c inv=q .left*F X Z t*(t-v) := by
  unfold H
  rw [P.sq0,P.sq1,fixed_correction P c inv .zero (qh _) (dh _),
    fixed_correction P c inv .first (qh _) (dh _),fixed_correction P c inv .second (qh _) (dh _)]
  simp only [sample,sites,atSlot,atFixed,label,total,pow_zero,pow_one,mul_one]
  ring

/-- Original-site product; there is no division by F(t), by t-v, by a
weight, or by any of the donor/fixed separations. -/
theorem original_donor_product (c inv : Site→K) (k1 u : K)
    (h : n .first=k1*m .first) (qh : ∀ i,q (atFixed i)=c i*m (atFixed i))
    (dh : ∀ i,inv i*Fi X Z i (label X Z i)=1) (localProd : q .left*n .left=u*(m .left)^2) :
    residual W V K0 K1 X Z t v k1 u c inv=0 := by
  unfold residual
  rw [donor_square P c inv qh dh,(donor_mass P h).1,(donor_mass P h).2]
  linear_combination (F X Z t)^2*(t-v)^2*localProd

end RKResearch.Certified.FiveCardinal
