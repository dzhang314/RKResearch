module

public import CardSemantic
public import CardLaws
public import CardGraph

@[expose] public section
namespace ERKPhysical.Cards
open Polynomial Finset
noncomputable def node (i : Fin 10) := v (nodeAddr i)
noncomputable def w (i : Fin 10) := v (wIds[i.val]!)
noncomputable def xs := nodeIds.map v
theorem nodalList : xs=(List.finRange 10).map node := by
  change nodeIds.map v=(List.finRange 10).map (fun i=>v (nodeIds[i.val]!))
  simpa only [List.map_map,Function.comp_def] using (congrArg (List.map v) indexList).symm
theorem dropList (i : Fin 10) : leaveOut xs i.val=(ixDrop i).map node := by
  rw [nodalList];simp [leaveOut,ixDrop]
theorem literalWeight (i : Fin 10) : w i=weight arReal xs i.val :=
  weightRep nodeIds i.val i.isLt _ (allWeights i)
noncomputable def np (i : Fin 10) := ∏ j∈univ.erase i,(X-C (node j) : ℝ[X])
noncomputable def nd (i : Fin 10) := ∏ j∈univ.erase i,(node i-node j)
theorem coeff_nodal (i : Fin 10) : pol (poly arReal (leaveOut xs i.val))=np i := by
  rw [poly_as_prod,dropList,np,←(indexFacts i).2.1,List.prod_toFinset _ (indexFacts i).1]
  simp [List.map_map,Function.comp_def]
theorem den_nodal (i : Fin 10) : ev arReal (xs[i.val]!) (poly arReal (leaveOut xs i.val))=nd i := by
  have eq : xs[i.val]! = node i := by
    have h : i.val<nodeIds.length := i.isLt
    simp [xs,node,nodeAddr,getElem!_pos,h]
  rw [eq,ev_is_eval,coeff_nodal,np,nd]
  simp [Polynomial.eval_prod]
theorem inverse_nodal (i : Fin 10) : (nd i)⁻¹ • np i=Lagrange.basis univ node i := by
  simp only [Polynomial.smul_eq_C_mul,np,nd,Lagrange.basis,Lagrange.basisDivisor,Finset.prod_mul_distrib]
  simp [←map_prod]
theorem cardinal_weight (i : Fin 10) : w i=mu 10 (Lagrange.basis univ node i) := by
  have hn : (poly arReal (leaveOut xs i.val)).length=10 := by rw [poly_length,dropList,List.length_map,(indexFacts i).2.2]
  rw [literalWeight,weight,den_nodal,bm_mu,hn,coeff_nodal,←inverse_nodal,map_smul]
  rfl
theorem distinct_nodes : Function.Injective node := by
  intro i j he;by_contra h
  have a:=all_material_bounds _ (node_bounds.1 i)
  have b:=all_material_bounds _ (node_bounds.1 j)
  change v (nodeAddr i)=v (nodeAddr j) at he
  rw [ERKShort.Box.bound] at a b
  rw [he] at a
  rcases node_bounds.2 i j h with d|d
  · have hd : ((dbox (nodeAddr i)).hi:ℝ)<(dbox (nodeAddr j)).lo := by exact_mod_cast d
    linarith only [a.2,b.1,hd]
  · have hd : ((dbox (nodeAddr j)).hi:ℝ)<(dbox (nodeAddr i)).lo := by exact_mod_cast d
    linarith only [a.1,b.2,hd]
/-- The literal pooled (pre-double) physical readout is the degree-nine
first-Beta interpolatory rule on the ten distinct real construction nodes. -/
theorem polynomial_payout (f : ℝ[X]) (h : f.degree<10) :
    ∑ i,w i*f.eval (node i)=mu 10 f := by
  have hdeg : f.degree < ((univ : Finset (Fin 10)).card:WithBot Nat) := by simpa using h
  have hp:=Lagrange.eq_interpolate distinct_nodes.injOn hdeg
  conv_rhs=>rw [hp,Lagrange.interpolate_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  try simp only [Function.comp_apply]
  rw [cardinal_weight,←Polynomial.smul_eq_C_mul,map_smul]
  simp [mul_comm]
theorem scalar_mass : ∑ i,w i=1/2 := by
  have h:=polynomial_payout (1:ℝ[X]) (by norm_num)
  simp only [eval_one,mul_one] at h
  rw [h,mu_apply];simp [Polynomial.coeff_one,simpleMoment,arReal]
#print axioms polynomial_payout
#print axioms scalar_mass
#print axioms cardinal_weight
end ERKPhysical.Cards
