module

public import NativeScalarPayout
public import SquareClockJoin

@[expose] public section

namespace ERKPhysical.FinalQuadratic
open Cards ClockMesh NativeScalar Polynomial Finset
open scoped Matrix
set_option maxRecDepth 150000
set_option maxHeartbeats 0

private theorem pol_degree (cs : List ℝ) : (pol cs).natDegree≤cs.length-1 := by
  induction cs with
  | nil=>simp [pol]
  | cons a cs ih =>
    cases cs with
    | nil=>simp [pol]
    | cons v vs =>
      have hn := natDegree_add_le (C a) (X*pol (v::vs)) 
      have hy := natDegree_mul_le (p:=(X:ℝ[X])) (q:=pol (v::vs))
      simp only [natDegree_C,natDegree_X,List.length_cons] at hn hy ih
      rw [pol]
      simp only [List.length_cons] 
      omega

private theorem dg : Gpoly.natDegree<6 := by
  have h := pol_degree (gIds.map v)
  change (pol (gIds.map v)).natDegree<6
  have e : (gIds.map v).length=6 := by simp [gIds]
  rw [e] at h
  omega

private theorem dg2 : (Gpoly^2).natDegree<11 :=
  lt_of_le_of_lt (natDegree_pow_le_of_le 2 (Nat.le_of_lt_succ dg)) (by decide)

private theorem dpU : Pu.natDegree<10 := by
  have h := pol_degree (poly arReal (puNodes.map v))
  rw [poly_length,List.length_map,show puNodes.length=9 by decide +kernel] at h
  exact Nat.lt_of_le_of_lt h (by decide)
private theorem dpE : Pe.natDegree<10 := by
  have h := pol_degree (poly arReal (peNodes.map v))
  rw [poly_length,List.length_map,show peNodes.length=9 by decide +kernel] at h
  exact Nat.lt_of_le_of_lt h (by decide)

private theorem dShift (P : ℝ[X]) (hP : P.natDegree<10) :
    ((X-C (v 7))*P).natDegree<11 := by
  have h := natDegree_mul_le (p:=(X-C (v 7):ℝ[X])) (q:=P)
  rw [natDegree_X_sub_C] at h
  omega

private theorem shortNu (P : ℝ[X]) (hP : P.natDegree<10) : nu 11 P=nu 10 P := by
  rw [nu_apply,nu_apply,sum_range_succ _ 10,coeff_eq_zero_of_natDegree_lt hP,zero_mul,add_zero]

private theorem shiftNu (P : ℝ[X]) (hP : P.natDegree<10) :
    nu 11 ((X-C (v 7))*P)=nu 11 (X*P)-v 7*nu 10 P := by
  rw [sub_mul,map_sub,←Polynomial.smul_eq_C_mul,map_smul,shortNu P hP]
  rfl

def eligible (j : Fin 17) : Prop := j.val=0∨6≤j.val
instance (j : Fin 17) : Decidable (eligible j) := by unfold eligible; infer_instance
def physicalAddr : Array Nat := #[1304,1304,1304,1304,1304,1304,8,0,1,2,9,5,3,3,125,7,10]

private theorem physicalClocks (j : Fin 17) (h : eligible j) :
    clock j=v (physicalAddr[j.val]!) := by
  unfold eligible at h
  have hs : j.val=0∨j.val=6∨j.val=7∨j.val=8∨j.val=9∨j.val=10∨j.val=11∨j.val=12∨j.val=13∨j.val=14∨j.val=15∨j.val=16 := by omega
  rcases hs with e0|e6|e7|e8|e9|e10|e11|e12|e13|e14|e15|e16
  · have js : j=(0:Fin 17) := Fin.ext e0
    subst j
    rw [e0,show physicalAddr[0]! = 1304 by decide +kernel]
    exact c0
  · have js : j=(6:Fin 17) := Fin.ext e6
    subst j
    rw [e6,show physicalAddr[6]! = 8 by decide +kernel]
    exact c6
  · have js : j=(7:Fin 17) := Fin.ext e7
    subst j
    rw [e7,show physicalAddr[7]! = 0 by decide +kernel]
    exact c7
  · have js : j=(8:Fin 17) := Fin.ext e8
    subst j
    rw [e8,show physicalAddr[8]! = 1 by decide +kernel]
    exact c8
  · have js : j=(9:Fin 17) := Fin.ext e9
    subst j
    rw [e9,show physicalAddr[9]! = 2 by decide +kernel]
    exact c9
  · have js : j=(10:Fin 17) := Fin.ext e10
    subst j
    rw [e10,show physicalAddr[10]! = 9 by decide +kernel]
    exact c10
  · have js : j=(11:Fin 17) := Fin.ext e11
    subst j
    rw [e11,show physicalAddr[11]! = 5 by decide +kernel]
    exact c11
  · have js : j=(12:Fin 17) := Fin.ext e12
    subst j
    rw [e12,show physicalAddr[12]! = 3 by decide +kernel]
    exact c12
  · have js : j=(13:Fin 17) := Fin.ext e13
    subst j
    rw [e13,show physicalAddr[13]! = 3 by decide +kernel]
    exact c13
  · have js : j=(14:Fin 17) := Fin.ext e14
    subst j
    rw [e14,show physicalAddr[14]! = 125 by decide +kernel]
    exact c14
  · have js : j=(15:Fin 17) := Fin.ext e15
    subst j
    rw [e15,show physicalAddr[15]! = 7 by decide +kernel]
    exact c15
  · have js : j=(16:Fin 17) := Fin.ext e16
    subst j
    rw [e16,show physicalAddr[16]! = 10 by decide +kernel]
    exact c16

private theorem posZero (j : Fin 17) (h : ¬ eligible j) : b j=0 := by
  unfold eligible at h
  exact rough_b_zero j (by omega) (by omega)

private theorem puMask : ∀ j:Fin 17,eligible j→j≠12→j≠13→
    physicalAddr[j.val]! =7 ∨ physicalAddr[j.val]! ∈ puNodes := by decide +kernel
private theorem peMask : ∀ j:Fin 17,eligible j→j≠16→
    physicalAddr[j.val]! =7 ∨ physicalAddr[j.val]! ∈ peNodes := by decide +kernel

private theorem rootZero (ids : List Nat) (q : Nat) (hq : q∈ids) :
    (pol (poly arReal (ids.map v))).eval (v q)=0 := by
  rw [poly_as_prod,eval_list_prod]
  apply List.prod_eq_zero
  rw [List.map_map,List.map_map]
  apply List.mem_map.mpr
  exact ⟨q,hq,by simp [Function.comp_def]⟩

private theorem oldNotU (j : Fin 17) (hu:j≠12) (hv:j≠13) :
    b j*((X-C (v 7))*Pu).eval (clock j)=0 := by
  by_cases hg : eligible j
  · rw [physicalClocks j hg,eval_mul]
    rcases puMask j hg hu hv with hy|hs
    · rw [hy,eval_sub,eval_X,eval_C,sub_self,zero_mul,mul_zero]
    · rw [show Pu.eval (v (physicalAddr[j.val]!))=0 from rootZero _ _ hs,mul_zero,mul_zero]
  · rw [posZero j hg,zero_mul]

private theorem oldNotE (j : Fin 17) (he:j≠16) :
    b j*((X-C (v 7))*Pe).eval (clock j)=0 := by
  by_cases hg : eligible j
  · rw [physicalClocks j hg,eval_mul]
    rcases peMask j hg he with hy|hs
    · rw [hy,eval_sub,eval_X,eval_C,sub_self,zero_mul,mul_zero]
    · rw [show Pe.eval (v (physicalAddr[j.val]!))=0 from rootZero _ _ hs,mul_zero,mul_zero]
  · rw [posZero j hg,zero_mul]

private theorem pairedSlice (f : Fin 17→ℝ)
    (h : ∀ j:Fin 17,j≠12→j≠13→f j=0) : (∑ j:Fin 17,f j)=f 12+f 13 := by
  let s : Finset (Fin 17) := {12,13}
  have ht : ∀ j∈(univ:Finset (Fin 17)),j∉s→f j=0 := by
    intro j _ hj
    simp [s] at hj
    exact h j hj.1 hj.2
  rw [←Finset.sum_subset (Finset.subset_univ s) ht]
  exact sum_pair (by decide : (12:Fin 17)≠13)

theorem actualCardU : (b 12+b 13)*(v 1209*(v 3-v 7))=v 1252 := by
  have p := actualOrdinaryPolynomial ((X-C (v 7))*Pu) 11 (by decide) (dShift Pu dpU)
  rw [pairedSlice _ oldNotU,eval_mul,eval_mul,c12,c13,eval_sub,eval_X,eval_C,
    ←ku_literal,shiftNu Pu dpU,←iu_literal] at p
  linarith [p]

theorem actualCardE : b 16*(v 1217*(1-v 7))=v 1287 := by
  have p := actualOrdinaryPolynomial ((X-C (v 7))*Pe) 11 (by decide) (dShift Pe dpE)
  have he : clock 16=1 := terminal_clock
  rw [Finset.sum_eq_single 16 (fun j _ h=>oldNotE j h) (by simp),
    eval_mul,he,eval_sub,eval_X,eval_C,←ke_literal,shiftNu Pe dpE,←ie_literal] at p
  linarith [p]

theorem bBaseMean : (∑ i:Fin 17,b i*baseH i)=v 137 := by
  rw [g0_literal]
  exact actualOrdinaryPolynomial Gpoly 6 (by decide) dg

theorem bBaseSquare : (∑ i:Fin 17,b i*(baseH i)^2)=v 1103 := by
  rw [square_literal]
  have h := actualOrdinaryPolynomial (Gpoly^2) 11 (by decide) dg2
  simpa only [baseH,clock,Polynomial.eval_pow] using h

/-- Genuine physical quadratic endpoint on the actual seventeen-stage
tableau, at the same root and with both signed pair amplitudes retained. -/
theorem actualEndSquare : b ⬝ᵥ (fun j : Fin 17=>endH j*endH j)=0 :=
  native_square_after_clock_binding terminal_clock bBaseMean bBaseSquare actualCardU actualCardE

#print axioms actualCardU
#print axioms actualCardE
#print axioms actualEndSquare
end ERKPhysical.FinalQuadratic
