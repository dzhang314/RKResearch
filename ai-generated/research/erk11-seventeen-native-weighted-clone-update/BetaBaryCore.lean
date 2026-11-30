
module

public import BetaCloneFrame
public import ThetaBeta

@[expose] public section

namespace ERKPhysical.BetaTables
open ClockMesh NativeScalar HeadBasis Cards Polynomial Finset Donor ERK11CloneLagrange
open scoped Matrix
set_option maxRecDepth 18000
set_option maxHeartbeats 230000

noncomputable def nodalAtFresh (r : Fin 2) : ℝ :=
  (wholeNodalβ (beforeβ r)).eval (xFresh r)

theorem denomβ_ne (r : Fin 3) (i : Fin (nSite r)) : denomβ r i≠0 := by
  unfold denomβ
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  apply sub_ne_zero.mpr
  intro eq
  exact (Finset.mem_erase.mp hj).1 ((siteDistinct r eq).symm)

theorem fresh_ne_old_site (r : Fin 2) (i : Fin (nOld r)) :
    xFresh r≠siteβ (beforeβ r) i := by
  intro e
  rw [←freshSite r,←afterSitesOld r i] at e
  have h := congrArg (fun i:Fin (nSite (afterβ r))=>i.val) (siteDistinct _ e)
  change nOld r=i.val at h
  exact (Nat.ne_of_lt i.isLt) h.symm

theorem nodalAtFresh_ne (r : Fin 2) : nodalAtFresh r≠0 := by
  unfold nodalAtFresh wholeNodalβ
  exact Lagrange.eval_nodal_not_at_node (fun i _=>fresh_ne_old_site r i)

private theorem denom_as_full (r : Fin 3) (i : Fin (nSite r)) :
    denomβ r i=∏ j:Fin (nSite r),if j=i then 1 else siteβ r i-siteβ r j := by
  let f (j : Fin (nSite r)) := if j=i then (1:ℝ) else siteβ r i-siteβ r j
  calc
    denomβ r i=∏ j∈univ.erase i,f j := by
      unfold denomβ
      apply Finset.prod_congr rfl
      intro j hj
      simp only [f,ite_eq_right (Finset.mem_erase.mp hj).1]
    _=∏ j:Fin (nSite r),f j := by
      apply Finset.prod_subset (Finset.erase_subset i univ)
      intro j _ hj
      have e : j=i := by by_contra h; exact hj (mem_erase.mpr ⟨h,mem_univ _⟩)
      simp [f,e]
    _=_ := rfl

theorem newDenomOld (r : Fin 2) (i : Fin (nOld r)) :
    denomβ (afterβ r) i.castSucc=(siteβ (beforeβ r) i-xFresh r)*denomβ (beforeβ r) i := by
  let F (j : Fin (nOld r+1)) := if j=i.castSucc then (1:ℝ)
    else siteβ (afterβ r) i.castSucc-siteβ (afterβ r) j
  have nl : Fin.last (nOld r) ≠ i.castSucc := by
    intro h
    have h' := congrArg (fun j:Fin (nOld r+1)=>j.val) h
    change nOld r=i.val at h'
    exact (Nat.ne_of_lt i.isLt) h'.symm
  have Hb : denomβ (beforeβ r) i=
    ∏ j:Fin (nOld r),if j=i then 1 else siteβ (beforeβ r) i-siteβ (beforeβ r) j :=
      denom_as_full (beforeβ r) i
  calc
    denomβ (afterβ r) i.castSucc = ∏ j:Fin (nOld r+1),F j :=
      denom_as_full (afterβ r) i.castSucc
    _=(siteβ (beforeβ r) i-xFresh r)*(∏ j:Fin (nOld r),
      if j=i then 1 else siteβ (beforeβ r) i-siteβ (beforeβ r) j) := by
        rw [Fin.prod_univ_castSucc]
        simp only [F,afterSitesOld,freshSite,ite_eq_right nl,Fin.castSucc_inj]
        ring
    _=_ := congrArg (fun z:ℝ=>(siteβ (beforeβ r) i-xFresh r)*z) Hb.symm

theorem newDenomFresh (r : Fin 2) :
    denomβ (afterβ r) (Fin.last (nOld r))=nodalAtFresh r := by
  let F (j : Fin (nOld r+1)) := if j=Fin.last (nOld r) then (1:ℝ)
    else siteβ (afterβ r) (Fin.last (nOld r))-siteβ (afterβ r) j
  have nl (i : Fin (nOld r)) : i.castSucc≠Fin.last (nOld r) := by
    intro h
    have h' := congrArg (fun j:Fin (nOld r+1)=>j.val) h
    change i.val=nOld r at h'
    exact (Nat.ne_of_lt i.isLt) h'
  calc
    denomβ (afterβ r) (Fin.last (nOld r)) = ∏ j:Fin (nOld r+1),F j :=
      denom_as_full (afterβ r) (Fin.last (nOld r))
    _=(∏ j:Fin (nOld r),(xFresh r-siteβ (beforeβ r) j)) := by
      rw [Fin.prod_univ_castSucc]
      simp only [F,afterSitesOld,freshSite,ite_eq_right (nl _),ite_true,mul_one]
    _=_ := by
      unfold nodalAtFresh wholeNodalβ
      exact Lagrange.eval_nodal.symm

theorem cardinalAtFreshFactor (r : Fin 2) (i : Fin (nOld r)) :
    (xFresh r-siteβ (beforeβ r) i)*
      (Lagrange.basis univ (siteβ (beforeβ r)) i).eval (xFresh r)=
      (denomβ (beforeβ r) i)⁻¹*nodalAtFresh r := by
  have e := congrArg (fun p:ℝ[X]=>p.eval (xFresh r)) (nodal_mul_basisβ (beforeβ r) i)
  simpa only [eval_mul,eval_sub,eval_X,eval_C,Polynomial.smul_eq_C_mul,nodalAtFresh] using e


#print axioms newDenomOld
end ERKPhysical.BetaTables
