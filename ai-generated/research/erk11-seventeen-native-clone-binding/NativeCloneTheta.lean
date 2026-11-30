module

public import CloneLiftSums

@[expose] public section

namespace ERKPhysical.ClockMesh
open Cards Finset Polynomial ERK11CloneLagrange
open scoped Matrix
set_option maxRecDepth 125000
set_option maxHeartbeats 0

noncomputable def iDen0 (i : Nat) : ℝ :=
  if h:i<nOld (0:Fin 2) then (den univ (site 0) ⟨i,h⟩)⁻¹ else 0
noncomputable def bary0 (i : Nat) : ℝ := 2*iDen0 i/iDen0 7

private theorem invDen0Rep (i : Nat) (hi : i<nOld (0:Fin 2)) :
    Represents (omDen (refs (oldNodeIds[0]!)) i) (iDen0 i) := by
  rw [iDen0,dif_pos hi]
  exact nativeInvDen 0 ⟨i,hi⟩

private theorem iDen7nz : iDen0 7≠0 := by
  rw [iDen0,dif_pos (by decide : 7<nOld (0:Fin 2))]
  exact inv_ne_zero (trueDenNonzero 0 ⟨7,by decide⟩)

private theorem theta0Rep (j : Nat) (hj : j<14) :
    Represents (firstTheta j) (liftReal bary0 j) := by
  by_cases hd : j=12∨j=13
  · have hm : (2:ℝ)⁻¹*bary0 7=1 := by unfold bary0; field_simp [iDen7nz]
    have ho : Represents (some oneAddr) (1:ℝ) := by
      have h : v oneAddr=1 := one_V
      rw [←h]
      exact immediate _
    rcases hd with e|e <;> subst j <;> simpa [firstTheta,liftReal,hm] using ho
  · have hu : j≠12 := fun h=>hd (.inl h)
    have hv : j≠13 := fun h=>hd (.inr h)
    by_cases hz:j=0
    · subst j
      simpa [firstTheta,liftReal,bary0,arRef] using divRep
        (mul_rep (literal_rep 2 1) (invDen0Rep 0 (by decide))) (invDen0Rep 7 (by decide))
    · have hp : 0<j := Nat.pos_of_ne_zero hz
      by_cases hr : j<6
      · have h : v zeroAddr=0 := zero_V
        simpa [firstTheta,liftReal,hu,hv,hz,hp,hr,h] using immediate zeroAddr
      · have hn : j-5<nOld (0:Fin 2) := by change j-5<8; omega
        simpa [firstTheta,liftReal,bary0,arRef,hu,hv,hz,hp,hr,Nat.not_le.mpr hj] using divRep
          (mul_rep (literal_rep 2 1) (invDen0Rep (j-5) hn)) (invDen0Rep 7 (by decide))

theorem literalBarycentricTap (j : Nat) (hj : j<14) :
    thetaRead 0 j=liftReal bary0 j :=
  theta0Rep j hj _ (_root_.of_decide_eq_true (memberTrue theta14Gate hj))

theorem literalFirstThetaEmpty : oldNull 0 ⬝ᵥ (1:Fin 17→ℝ)=0 := by
  have hn : (cloneIdx (0:Fin 2)).val=14 := rfl
  rw [cutDot _ _ 14 (by decide) (fun j hj=>by simp [oldNull,hn,Nat.not_lt.mpr hj])]
  have rt :
      (∑ j∈range 14,oldNull 0 (atStage j)*(1:Fin 17→ℝ) (atStage j))=
       ∑ j∈range 14,liftReal bary0 j*(1:ℝ) := by
    apply Finset.sum_congr rfl
    intro j hj
    have h:=mem_range.mp hj
    have h17 : j<17 := by omega
    simp only [oldNull,hn,atStage,Nat.mod_eq_of_lt h17,if_pos h,Pi.one_apply]
    rw [literalBarycentricTap j h]
  rw [rt,show (14:Nat)=14+(0:Fin 2).val by rfl,lift_regroup]
  simp only [poolNat,show (1+1:ℝ)/2=1 by norm_num,ite_self,mul_one]
  let f (k : Nat) := bary0 k
  change (∑ k∈range (nOld (0:Fin 2)),f k)=0
  rw [←Fin.sum_univ_eq_sum_range f (nOld (0:Fin 2))]
  have h : (∑ k:Fin (nOld (0:Fin 2)),f k)=
      2*(∑ k:Fin (nOld (0:Fin 2)),(den univ (site 0) k)⁻¹)/iDen0 7 := by
    simp only [div_eq_mul_inv,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    have h0 : iDen0 k.val=(den univ (site 0) k)⁻¹ := by
      rw [iDen0,dif_pos k.isLt]
    change 2*iDen0 k.val*(iDen0 7)⁻¹=_
    rw [h0]
  rw [h,trueBarycentricMass,mul_zero,zero_div]

noncomputable def atomX (j : Fin 17) : ℝ := if j.val=14 then 1 else 0

theorem literalDeltaX : oldNull 1=atomX-cloneOld 0 := by
  funext j
  have h0 : (cloneIdx (0:Fin 2)).val=14 := rfl
  have h1 : (cloneIdx (1:Fin 2)).val=15 := rfl
  by_cases h : j.val<14
  · have h15 : j.val<15 := by omega
    have hn : j.val≠14 := by omega
    have e := _root_.of_decide_eq_true (memberTrue theta15Gate.1 h)
    have hr : thetaRead (1:Fin 2) j.val= -liftedRead 0 j.val :=
      (neg_rep (immediate (liftedHIds[0]!)[j.val]!)) _ e
    simp [oldNull,cloneOld,atomX,h0,h1,h,h15,hn,hr]
  by_cases e:j.val=14
  · have v1 : thetaRead (1:Fin 2) 14=1 := by
      change v ((ThetaIds[1]!)[14]!)=1
      rw [theta15Gate.2];exact one_V
    simp [oldNull,cloneOld,atomX,h0,h1,e,v1]
  · have h15 : ¬(j.val<15) := by omega
    simp [oldNull,cloneOld,atomX,h0,h1,h,h15,e]

theorem literalSecondThetaEmpty : oldNull 1 ⬝ᵥ (1:Fin 17→ℝ)=0 := by
  rw [literalDeltaX]
  simp only [dotProduct,Pi.sub_apply,Pi.one_apply,mul_one,Finset.sum_sub_distrib]
  have l := literalLiftUnit (0:Fin 2)
  simp only [dotProduct,Pi.one_apply,mul_one] at l
  rw [l]
  have m : (∑ j:Fin 17,atomX j)=1 := by
    unfold atomX
    rw [Finset.sum_eq_single (14:Fin 17)]
    · rfl
    · intro j _ hj
      by_cases eq:j.val=14
      · exact False.elim (hj (Fin.ext eq))
      · simp [eq]
    · simp
  rw [m,sub_self]

#print axioms literalFirstThetaEmpty
#print axioms literalDeltaX
#print axioms literalSecondThetaEmpty
end ERKPhysical.ClockMesh
