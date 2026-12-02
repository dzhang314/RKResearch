module

public import RKCert.ReviewedNative.SDIRK9GradedDualRoles
public import RKCert.ReviewedNative.RootedTreeHalfBankMatrix

@[expose] public section

/-! Convert the paid original scalar projections to all generator
premises of the two-sided rooted-tree bank, over the literal fourteen
coordinates. No basis independence or unverified matrix inversion enters. -/
namespace RKResearch.Certified.SDIRK9Graded
open RootedTreeHalfBank
open scoped BigOperators Matrix

variable {F : Type*} [CommRing F] {D : Symbols} {f : Nat→F}

structure Coordinates (D : Symbols) (f : Nat→F) (v : Axis→F) (J : Nat→Join F (Axis→F)) : Prop where
  seed : v=lowVec D f 1 ⟨0,by decide⟩
  knownRight : ∀ j (b : Fin (loCount j)) x,timesMat D f true j b *ᵥ x=J j x (lowVec D f j b)
  knownLeft : ∀ i (a : Fin (loCount i)) j y,
    timesMat D f false i a *ᵥ (gradeMatrix D f j *ᵥ y)=J j (lowVec D f i a) y

theorem Paid.terminal_low (P : Paid D f) (n : Nat) (a : Fin (loCount n)) :
    rowMap (terminal D f n) (lowVec D f n a)=0 := by
  change (∑ h:Axis,terminal D f n h*lowVec D f n a h)=0
  rw [Fin.sum_univ_castSucc]
  have front : (∑ h : Fin 13,terminal D f n h.castSucc*lowVec D f n a h.castSucc)=
      (n:F)*∑ h:Fin 13,f (D.w h)*f (D.low n a h) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h _
    simp [terminal,lowVec,h.isLt,mul_assoc]
  rw [front,P.smallOutput]
  simp [terminal,lowVec]

theorem Paid.terminal_high (P : Paid D f) (n : Nat) (hn : 5≤n) (up : n≤9) :
    Fits (R:=F) (fun i=>rowMap (highVec D f n i)) (rowMap (terminal D f n)) :=
  fitted_rows _ _ _ (P.lastSource n hn up)

variable {v : Axis→F} {J : Nat→Join F (Axis→F)}

theorem Paid.lateFitL (P : Paid D f) (C : Coordinates D f v J) (n k : Nat)
    (hn : 5≤n) (up : n≤9) (a : Fin (loCount k)) (t : Fin (hiCount (n+k))) :
    Fits (R:=F) (fun i=>rowMap (highVec D f n i))
      (pullLeft (J k) (rowMap (highVec D f (n+k) t)) (lowVec D f k a)) := by
  have eq : pullLeft (J k) (rowMap (highVec D f (n+k) t)) (lowVec D f k a)=
      rowMap (highVec D f (n+k) t ᵥ* timesMat D f true k a) := by
    apply LinearMap.ext
    intro x
    change rowMap (highVec D f (n+k) t) (J k x (lowVec D f k a))=_
    rw [← C.knownRight,rowMap_mulVec]
  rw [eq]
  exact fitted_rows _ _ _ (P.leftPull n k hn up a t)

theorem Paid.lateFitR (P : Paid D f) (C : Coordinates D f v J) (n k : Nat)
    (hn : 5≤n) (up : n≤9) (a : Fin (loCount k)) (t : Fin (hiCount (n+k))) :
    Fits (R:=F) (fun i=>rowMap (highVec D f n i))
      (pullRight (J n) (rowMap (highVec D f (n+k) t)) (lowVec D f k a)) := by
  have eq : pullRight (J n) (rowMap (highVec D f (n+k) t)) (lowVec D f k a)=
      rowMap ((highVec D f (n+k) t ᵥ* timesMat D f false k a) ᵥ* gradeMatrix D f n) := by
    apply LinearMap.ext
    intro x
    change rowMap (highVec D f (n+k) t) (J n (lowVec D f k a) x)=_
    rw [← C.knownLeft,rowMap_mulVec,rowMap_mulVec]
  rw [eq]
  exact fitted_rows _ _ _ (P.rightPull n k hn up a t)

def Paid.fitted (P : Paid D f) (C : Coordinates D f v J) : Fitted 9 4 v J where
  lowCount := loCount
  highCount := hiCount
  low := lowVec D f
  high n t := rowMap (highVec D f n t)
  cutoff_pos := by decide
  order_bound := by decide
  leaf := ⟨⟨0,by decide⟩,C.seed.symm⟩
  low_join i j _ _ _ h a b := by
    rw [← C.knownRight]
    exact coordinate_fit _ _ _ (P.smallJoin i j a b h)
  boundary i j _ _ _ h _ _ t a b := by
    rw [← C.knownRight]
    exact P.boundary i j a b h t
  later_left i j _ _ hp hi _ t b := P.lateFitL C i j hi (by omega) b t
  later_right i j _ _ hp _ hj t a := by
    let t' : Fin (hiCount (j+i)) := ⟨t.val,by simpa only [Nat.add_comm j i] using t.isLt⟩
    have e := P.lateFitR C j i hj (by omega) a t'
    have hrow : highVec D f (j+i) t'=highVec D f (i+j) t := by
      funext h
      change f (D.high (j+i) t.val h)=f (D.high (i+j) t.val h)
      rw [Nat.add_comm j i]
    rw [hrow] at e
    exact e

end RKResearch.Certified.SDIRK9Graded
