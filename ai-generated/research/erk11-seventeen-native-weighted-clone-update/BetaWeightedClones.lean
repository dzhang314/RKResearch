
module

public import BetaCloneFrame

@[expose] public section

namespace ERKPhysical.BetaTables
open ClockMesh NativeScalar HeadBasis Cards Polynomial Finset
open ERK11CloneLagrange
open scoped Matrix
set_option maxRecDepth 21000
set_option maxHeartbeats 210000

theorem scalarBasisDegree (r : Fin 2) (k : Fin (nOld r)) :
    (Lagrange.basis univ (siteβ (beforeβ r)) k).natDegree < nOld r := by
  have q := Lagrange.natDegree_basis (siteDistinct (beforeβ r)).injOn
    (mem_univ (show Fin (nSite (beforeβ r)) from k))
  change (Lagrange.basis univ (siteβ (beforeβ r)) k).natDegree=
    (univ:Finset (Fin (nOld r))).card-1 at q
  rw [card_univ,Fintype.card_fin] at q
  unfold nOld at q ⊢
  omega

theorem nextMassCoord (r : Fin 2) (m : Nat) (hm:1≤m) (h3:m≤3)
    (i : Fin (nOld r)) :
    massβ (afterβ r) m i.castSucc =
      massβ (beforeβ r) m i-
        alphaβ r m*(Lagrange.basis univ (siteβ (beforeβ r)) i).eval (xFresh r) := by
  let L : ℝ[X] := Lagrange.basis univ (siteβ (beforeβ r)) i
  have d : L.natDegree < nOld r := scalarBasisDegree r i
  have d0 : L.degree < (nSite (beforeβ r):WithBot Nat) :=
    degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr d)
  have d1 : L.degree < (nSite (afterβ r):WithBot Nat) := degree_le_natDegree.trans_lt
    (WithBot.coe_lt_coe.mpr (show L.natDegree < nOld r+1 by omega))
  have m0 : m≤(if (beforeβ r).val=0 then 5 else 3) := by split <;> omega
  have m1 : m≤(if (afterβ r).val=0 then 5 else 3) := by rw [ite_eq_right (afterGate r)]; exact h3
  have S0 := polynomialβ (beforeβ r) m hm m0 L d0
  have S1 := polynomialβ (afterβ r) m hm m1 L d1
  have dOld : betaPoly m (nSite (afterβ r)) L=betaPoly m (nSite (beforeβ r)) L :=
    betaCap m _ _ (by change nOld r ≤ nOld r+1; omega) _ d
  rw [dOld,←S0] at S1
  change (∑ j:Fin (nOld r+1),massβ (afterβ r) m j*L.eval (siteβ (afterβ r) j))=
    (∑ j:Fin (nOld r),massβ (beforeβ r) m j*L.eval (siteβ (beforeβ r) j)) at S1
  rw [Fin.sum_univ_castSucc] at S1
  simp only [afterSitesOld,freshSite] at S1
  have evself : L.eval (siteβ (beforeβ r) i)=1 :=
    Lagrange.eval_basis_self (siteDistinct (beforeβ r)).injOn (mem_univ i)
  have evother (j : Fin (nOld r)) (hj:j≠i) :
      L.eval (siteβ (beforeβ r) j)=0 :=
    Lagrange.eval_basis_of_ne hj.symm (mem_univ j)
  have peel (f : Fin (nOld r)→ℝ) :
      (∑ j:Fin (nOld r),f j*L.eval (siteβ (beforeβ r) j))=f i := by
    rw [Finset.sum_eq_single i (fun j _ hj=>by rw [evother j hj,mul_zero]) (by simp),
      evself,mul_one]
  rw [peel (fun j=>massβ (afterβ r) m j.castSucc),peel (massβ (beforeβ r) m)] at S1
  unfold alphaβ
  linarith only [S1]

theorem literalCloneUpdate (r : Fin 2) (m : Nat) (hm:1≤m) (h3:m≤3) (f : Fin 17→ℝ) :
    qβ (afterβ r) m ⬝ᵥ f=(qβ (beforeβ r) m ⬝ᵥ f)+alphaβ r m*(deltaβ r ⬝ᵥ f) := by
  have h0 : m≤(if (beforeβ r).val=0 then 5 else 3) := by split <;> omega
  have h1 : m≤(if (afterβ r).val=0 then 5 else 3) := by rw [ite_eq_right (afterGate r)]; exact h3
  rw [qβ_dot (afterβ r) m hm h1 f,qβ_dot (beforeβ r) m hm h0 f,delta_read,actualCompactPick]
  change ((∑ i:Fin (nOld r+1),massβ (afterβ r) m i*pool f i.val)+_)=_
  rw [Fin.sum_univ_castSucc]
  have hp : pool f (Fin.last (nOld r)).val=f (cloneIdx r) := poolAtFresh r f
  rw [hp]
  have q :
      (∑ i:Fin (nOld r),massβ (afterβ r) m i.castSucc*pool f i.val)=
        (∑ i:Fin (nOld r),massβ (beforeβ r) m i*pool f i.val)-
          alphaβ r m*∑ i:Fin (nOld r),
            ((Lagrange.basis univ (siteβ (beforeβ r)) i).eval (xFresh r))*pool f i.val := by
    rw [Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [nextMassCoord r m hm h3 i]
    ring
  change ((∑ i:Fin (nOld r),massβ (afterβ r) m i.castSucc*pool f i.val)+
    alphaβ r m* f (cloneIdx r))+_=_
  rw [q]
  let old : ℝ := ∑ i:Fin (nOld r),massβ (beforeβ r) m i*pool f i.val
  let pick : ℝ := ∑ i:Fin (nOld r),
    ((Lagrange.basis univ (siteβ (beforeβ r)) i).eval (xFresh r))*pool f i.val
  let split : ℝ := (leakAddrβ m/(2*v 6))*(f 13-f 12)
  change (old-alphaβ r m*pick+alphaβ r m*f (cloneIdx r))+split =
    (old+split)+alphaβ r m*(f (cloneIdx r)-pick)
  ring

#print axioms nextMassCoord
#print axioms literalCloneUpdate
end ERKPhysical.BetaTables
