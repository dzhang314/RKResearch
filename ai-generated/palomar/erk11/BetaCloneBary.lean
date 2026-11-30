
module

public import BetaBaryCore
public import ThetaBeta
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace ERKPhysical.BetaTables
open ClockMesh NativeScalar HeadBasis Cards Polynomial Finset Donor ERK11CloneLagrange
open scoped Matrix
set_option maxRecDepth 18000
set_option maxHeartbeats 230000


private theorem oldInverseScale (d E x z L : ℝ) (hd:d≠0) (hn:z-x≠0)
    (h:(x-z)*L=d⁻¹*E) :
    E*((z-x)*d)⁻¹= -L := by
  field_simp [hd,hn] at h ⊢
  nlinarith only [h]

private theorem newInverseScale (E v : ℝ) (h:E≠0) : E*(E⁻¹*v)=v := by
  field_simp [h]

theorem literalDeltaBarycentric (r : Fin 2) (f : Fin 17→ℝ) :
    deltaβ r ⬝ᵥ f=nodalAtFresh r*compactBaryβ (afterβ r) f := by
  let n := nOld r
  let E := nodalAtFresh r
  let g (i : Fin (nOld r+1)) := (denomβ (afterβ r) i)⁻¹*pool f i.val
  let L (i : Fin (nOld r)) :=
    (Lagrange.basis univ (siteβ (beforeβ r)) i).eval (xFresh r)
  let S : ℝ := ∑ i:Fin (nOld r),L i*pool f i.val
  have split : compactBaryβ (afterβ r) f =
      (∑ i:Fin (nOld r),g i.castSucc)+g (Fin.last n) := Fin.sum_univ_castSucc g
  have last : E*g (Fin.last n)=f (cloneIdx r) := by
    have d : denomβ (afterβ r) (Fin.last n)=E := newDenomFresh r
    have p : pool f (Fin.last n).val=f (cloneIdx r) := poolAtFresh r f
    change E*((denomβ (afterβ r) (Fin.last n))⁻¹*pool f (Fin.last n).val)=_
    rw [d,p]
    exact newInverseScale _ _ (nodalAtFresh_ne r)
  have each (i : Fin (nOld r)) : E*g i.castSucc= -(L i*pool f i.val) := by
    have nz : siteβ (beforeβ r) i-xFresh r≠0 :=
      sub_ne_zero.mpr (Ne.symm (fresh_ne_old_site r i))
    have h := oldInverseScale (denomβ (beforeβ r) i) E (xFresh r) (siteβ (beforeβ r) i)
      (L i) (denomβ_ne (beforeβ r) i) nz (cardinalAtFreshFactor r i)
    have hc : denomβ (afterβ r) i.castSucc=
        (siteβ (beforeβ r) i-xFresh r)*denomβ (beforeβ r) i := newDenomOld r i
    change E*((denomβ (afterβ r) i.castSucc)⁻¹*pool f i.val)=_
    rw [hc,←mul_assoc,h,neg_mul]
  have recent : E*(∑ i:Fin (nOld r),g i.castSucc)= -S := by
    rw [Finset.mul_sum,←Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i _=>each i)
  have carry : E*compactBaryβ (afterβ r) f= -S+f (cloneIdx r) := by
    rw [split,mul_add,recent,last]
  have pick : cloneOld r ⬝ᵥ f=S := actualCompactPick r f
  change deltaβ r ⬝ᵥ f=E*compactBaryβ (afterβ r) f
  rw [delta_read,pick,carry]
  ring


theorem literalDeltaClock (r : Fin 2) (f : Fin 17→ℝ) :
    deltaβ r ⬝ᵥ (fun j=>clock j*f j)=
      xFresh r*(deltaβ r ⬝ᵥ f)+nodalAtFresh r*compactBaryβ (beforeβ r) f := by
  have hC : clock (cloneIdx r)=xFresh r := literalCloneClock r (fun _=>nativeX)
  rw [delta_read r (fun j=>clock j*f j),delta_read r f,actualCompactPick r (fun j=>clock j*f j),
    actualCompactPick r f,hC,compactBaryβ]
  have hLift :
      (∑ i:Fin (nOld r),
        (Lagrange.basis univ (siteβ (beforeβ r)) i).eval (xFresh r)*
        pool (fun j=>clock j*f j) i.val)=
      ∑ i:Fin (nOld r),
        (Lagrange.basis univ (siteβ (beforeβ r)) i).eval (xFresh r)*
        (siteβ (beforeβ r) i*pool f i.val) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [pool_times_clockβ (beforeβ r) i f]
  rw [hLift]
  have diff :
      xFresh r*(∑ i:Fin (nOld r),
        (Lagrange.basis univ (siteβ (beforeβ r)) i).eval (xFresh r)*pool f i.val)-
      (∑ i:Fin (nOld r),
        (Lagrange.basis univ (siteβ (beforeβ r)) i).eval (xFresh r)*
        (siteβ (beforeβ r) i*pool f i.val))=
      nodalAtFresh r*(∑ i:Fin (nOld r),(denomβ (beforeβ r) i)⁻¹*pool f i.val) := by
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have e := cardinalAtFreshFactor r i
    linear_combination (pool f i.val)*e
  let pick : ℝ := ∑ i:Fin (nOld r),
    (Lagrange.basis univ (siteβ (beforeβ r)) i).eval (xFresh r)*pool f i.val
  let cpick : ℝ := ∑ i:Fin (nOld r),
    (Lagrange.basis univ (siteβ (beforeβ r)) i).eval (xFresh r)*
    (siteβ (beforeβ r) i*pool f i.val)
  let B : ℝ := ∑ i:Fin (nOld r),(denomβ (beforeβ r) i)⁻¹*pool f i.val
  change xFresh r*f (cloneIdx r)-cpick=
    xFresh r*(f (cloneIdx r)-pick)+nodalAtFresh r*B
  change xFresh r*pick-cpick=nodalAtFresh r*B at diff
  linear_combination diff

#print axioms literalDeltaBarycentric
#print axioms literalDeltaClock
end ERKPhysical.BetaTables
