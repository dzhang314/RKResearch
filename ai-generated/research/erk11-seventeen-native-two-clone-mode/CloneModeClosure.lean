module

public import CloneModeNull

@[expose] public section

namespace ERKPhysical.HeadBasis
open ClockMesh NativeScalar FinalQuadratic ERKEndpoint ERKEndpoint.Reviewed
open RKResearch Cards Polynomial Finset ERK11CloneLagrange NativeOrdinary
open scoped Matrix
set_option maxRecDepth 9500
set_option maxHeartbeats 800000

private theorem primitive_as_advance (i : Fin 17) (t : Tree) :
    incoming A i (toRK t)=(t.order:ℝ)*(A*ᵥallProfile t) i := by
  simp only [incoming,allProfile,ERKEndpoint.Reviewed.norm,Matrix.mulVec_apply_eq_sum,
    FiniteRootedTree.factorial,PNat.mul_coe,Nat.cast_mul,ord,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem extendOne (r : Fin 2) (m : ModeBefore (14+r.val))
    (null : ∀ t:Tree,t.order ≤ 5 → oldNull r ⬝ᵥ allProfile t=0) :
    ModeBefore (14+r.val+1) := by
  intro t ht i elig hi
  by_cases old : i.val < 14+r.val
  · exact m t ht i elig old
  have new : i=cloneIdx r := Fin.ext (by unfold cloneIdx;change i.val=14+r.val;omega)
  subst i
  have hclock : clock (cloneIdx r)=xFresh r :=
    literalCloneClock r (fun _=>nativeX)
  have hU : cloneIdx r≠12 := by intro e; have z:=congrArg (fun j:Fin 17=>j.val) e;change 14+r.val=12 at z;omega
  have hV : cloneIdx r≠13 := by intro e; have z:=congrArg (fun j:Fin 17=>j.val) e;change 14+r.val=13 at z;omega
  rw [primitive_as_advance,literalCloneRead,null t ht,mul_zero,add_zero]
  have refold :
      (t.order:ℝ)*(cloneOld r ⬝ᵥ (A*ᵥallProfile t)) =
        cloneOld r ⬝ᵥ (fun i=>incoming A i (toRK t)) := by
    simp only [dotProduct,primitive_as_advance,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [refold,cloneOwn r t ht m,hclock,oldH,ite_eq_right hU,ite_eq_right hV,add_zero,baseH]
  exact congrArg (fun x=>xFresh r^t.order+amplitude t*Gpoly.eval x) hclock.symm

theorem throughX : ModeBefore 15 := extendOne 0 originalMode theta_kills
theorem throughY : ModeBefore 16 := extendOne 1 throughX (fun t ht=>x_null t ht throughX)

noncomputable def commonOldMode (t : FiniteRootedTree) : ℝ := amplitude (fromRK t)

theorem literalOldSmall : OldSmall := by
  intro t ht i ha hI
  let u := fromRK t
  have u_eq : (toRK u)=t := to_from t
  have size : u.order=(t.order:ℕ) := by rw [←ord,u_eq]
  have i16 : i.val < 16 := by
    by_contra! no
    exact hI (Fin.ext (by have := i.isLt;change i.val=16;omega))
  have main := throughY u (by omega) i ha i16
  have eps : amplitude u=0 := by rw [amplitude,lowAmplitude_small u (by omega),mul_zero]
  rw [u_eq,size,eps,zero_mul,add_zero] at main
  exact main

theorem literalOldMode : OldMode commonOldMode := by
  intro t ht i ha hI
  let u := fromRK t
  have u_eq : (toRK u)=t := to_from t
  have size : u.order=(t.order:ℕ) := by rw [←ord,u_eq]
  have i16 : i.val < 16 := by
    by_contra! no
    exact hI (Fin.ext (by have := i.isLt;change i.val=16;omega))
  have main := throughY u (by omega) i ha i16
  rw [u_eq,size,ht] at main
  exact main

/-- Once the shifted rooted row is paid, the actual seventeen-stage witness
has reviewed ordinary order exactly eleven. No early mode premise is left. -/
theorem exact_order11_from_shifted (hP : ShiftedTen) :
    HasOrder 11 A b ∧ ¬HasOrder 12 A b :=
  conditional_real_exact_order11 commonOldMode literalOldSmall literalOldMode hP

#print axioms throughY
#print axioms literalOldSmall
#print axioms literalOldMode
end ERKPhysical.HeadBasis
