
module

public import BetaBaryCore

@[expose] public section

namespace ERKPhysical.BetaTables
open ClockMesh NativeScalar HeadBasis Cards Polynomial Finset
set_option maxRecDepth 17000
set_option maxHeartbeats 125000

theorem newNodalProduct (r : Fin 2) :
    wholeNodalβ (afterβ r)=(X-C (xFresh r))*wholeNodalβ (beforeβ r) := by
  unfold wholeNodalβ Lagrange.nodal
  change (∏ j:Fin (nOld r+1),(X-C (siteβ (afterβ r) j) : ℝ[X]))=
    (X-C (xFresh r))*∏ j:Fin (nOld r),(X-C (siteβ (beforeβ r) j) : ℝ[X])
  rw [Fin.prod_univ_castSucc]
  simp only [afterSitesOld,freshSite,mul_comm]

theorem freshNumerator (r : Fin 2) :
    numerβ (afterβ r) (Fin.last (nOld r))=wholeNodalβ (beforeβ r) := by
  have e := Lagrange.nodal_eq_mul_nodal_erase (v:=siteβ (afterβ r))
    (Finset.mem_univ (show Fin (nSite (afterβ r)) from Fin.last (nOld r)))
  change wholeNodalβ (afterβ r)=
     (X-C (siteβ (afterβ r) (Fin.last (nOld r))))*numerβ (afterβ r) (Fin.last (nOld r)) at e
  rw [freshSite,newNodalProduct] at e
  exact mul_left_cancel₀ (X_sub_C_ne_zero _) e.symm

theorem alphaTimesNodal (r : Fin 2) (m : Nat) (hm:1≤m) (hm3:m≤3) :
    nodalAtFresh r*alphaβ r m=betaPoly m (nSite (afterβ r)) (wholeNodalβ (beforeβ r)) := by
  let k : Fin (nSite (afterβ r)) := Fin.last (nOld r)
  have h := literalMassβ (afterβ r) m hm (by rw [ite_eq_right (afterGate r)];exact hm3) k
  have den : denomβ (afterβ r) k=nodalAtFresh r := newDenomFresh r
  have num : numerβ (afterβ r) k=wholeNodalβ (beforeβ r) := freshNumerator r
  have e : Lagrange.basis univ (siteβ (afterβ r)) k=(nodalAtFresh r)⁻¹ • wholeNodalβ (beforeβ r) := by
    rw [←actualBasisβ,den,num]
  rw [e,map_smul,smul_eq_mul] at h
  have h' : alphaβ r m= (nodalAtFresh r)⁻¹*betaPoly m (nSite (afterβ r)) (wholeNodalβ (beforeβ r)) := h
  rw [h']
  field_simp [nodalAtFresh_ne]

#print axioms alphaTimesNodal
end ERKPhysical.BetaTables

