module

public import Tableau
public import AdjGraph

@[expose] public section
namespace ERKPhysical
open scoped Matrix
open ERKShort Finset
private theorem directNeg {i a : Nat} (h : unaryOK 3 i a=true) : v i= -v a := by
  obtain ⟨hk,ha,hl⟩:=of_decide_eq_true h
  rw [v,valAt.eq_1]
  change exprAt i (kind i) (left i) (right i) _ _ = _
  simp only [hk,hl,exprAt,dite_eq_left ha,v]
private theorem directInv {i a : Nat} (h : unaryOK 5 i a=true) : v i=(v a)⁻¹ := by
  obtain ⟨hk,ha,hl⟩:=of_decide_eq_true h
  rw [v,valAt.eq_1]
  change exprAt i (kind i) (left i) (right i) _ _ = _
  simp only [hk,hl,exprAt,dite_eq_left ha,v]
theorem neg_sound {o a : Nat} (h : negOK o a=true) : v o= -v a := by
  simp only [negOK,Bool.or_eq_true] at h
  rcases h with (h|h)|h
  · exact directNeg h
  · simpa using congrArg Neg.neg (directNeg h).symm
  · rcases of_decide_eq_true h with ⟨ha,he⟩|⟨ha,he⟩|⟨ha,he⟩ <;> subst_vars <;> simp [zero_V,one_V,minus_V]
theorem inv_sound {o a : Nat} (h : invOK o a=true) : v o=(v a)⁻¹ := by
  simp only [invOK,Bool.or_eq_true] at h
  rcases h with h|h
  · exact directInv h
  · obtain ⟨ha,he⟩:=of_decide_eq_true h;subst_vars;simp [one_V]
theorem nz_sound {a : Nat} (hh : noZero a=true) : v a≠0 := by
  have h : a<nRegs ∧ ((dbox a).hi<0 ∨ 0<(dbox a).lo) := of_decide_eq_true hh
  have g:=all_material_bounds a h.1
  intro e
  change ((dbox a).lo:ℝ)≤v a*ERKShort.U ∧ v a*ERKShort.U≤(dbox a).hi at g
  simp only [e,zero_mul] at g
  rcases h.2 with neg|pos
  · exact (not_lt.mpr g.2) (by exact_mod_cast neg)
  · exact (not_lt.mpr g.1) (by exact_mod_cast pos)

noncomputable def p : Fin 17→ℝ := fun j=>v (pids[j.val]!)
theorem final_weight_ne : b 16≠0 := nz_sound finalWeightGates.2.1
theorem old_complement (j : Fin 17) (hj : j.val<16) : b j*(1-(A *ᵥ 1) j)=p j := by
  rw [actual_clock];change v (idsB[j.val]!)*(1-v (idsC[j.val]!))=v (pids[j.val]!)
  rcases (adjColumns j.val hj).2 with ⟨hp,hb⟩|⟨hn,hd,hi,hz,hm⟩
  · rw [hb,hp,zero_V,zero_mul]
  · have den:=add_sound hd
    rw [one_V,neg_sound hn,←sub_eq_add_neg] at den
    rw [mul_sound hm,inv_sound hi,←den]
    field_simp [nz_sound hz]
private theorem prior_weight (i : Nat) (hi:i≤16) :
    v (bParts[i]!)=∑ k∈range i,v (idsB[k]!) := by
  induction i with
  | zero =>rw [finalWeightGates.2.2.2.2.1,zero_V];simp
  | succ i ih =>
    let idx : Fin 16:=⟨i,by omega⟩
    have h:=List.all_eq_true.mp finalWeightGates.2.2.2.2.2.1 idx (List.mem_finRange _)
    rw [add_sound h,ih (by omega),sum_range_succ]
theorem weight_normalized : b ⬝ᵥ 1=1 := by
  unfold dotProduct;simp only [Pi.one_apply,mul_one,b]
  rw [Fin.sum_univ_eq_sum_range (fun k : Nat=>v (idsB[k]!)) 17,show 17=16+1 by decide,sum_range_succ,
    ←prior_weight 16 (by decide),add_sound finalWeightGates.2.2.2.1,one_V,neg_sound finalWeightGates.2.2.1]
  ring

private theorem old_column (j : Nat) (hj:j<16) (i : Nat) (hi:i≤16) :
    v (os j i)=∑ k∈range i,v (idsB[k]!)*v (af k j) := by
  have c:=(adjColumns j hj).1
  induction i with
  | zero =>rw [c.2.1,zero_V];simp
  | succ i ih =>
    let idx:Fin 16:=⟨i,by omega⟩
    have h:=List.all_eq_true.mp c.1 idx (List.mem_finRange _)
    simp only [Bool.and_eq_true] at h
    rw [add_sound h.2,mul_sound h.1,ih (by omega),sum_range_succ]
/-- This is the literal reconstructed ordinary-output adjoint on all seventeen
columns, including rough donors, using the *same* chosen real root. -/
theorem ordinary_adjoint : b ᵥ* A = p := by
  funext j
  by_cases hj:j.val<16
  · have c:=(adjColumns j.val hj).1
    rw [Matrix.vecMul_apply]
    change (∑ i : Fin 17,v (idsB[i.val]!)*v (af i.val j.val))=v (pids[j.val]!)
    rw [Fin.sum_univ_eq_sum_range (fun k : Nat=>v (idsB[k]!)*v (af k j.val)) 17,Finset.sum_range_succ (fun k : Nat=>v (idsB[k]!)*v (af k j.val)) 16,←old_column j.val hj 16 (by decide),
        mul_sound c.2.2.2.2,inv_sound finalWeightGates.1,add_sound c.2.2.2.1,neg_sound c.2.2.1]
    field_simp [nz_sound finalWeightGates.2.1]
    <;> ring
  · have he : j=(16:Fin 17) := Fin.ext (by change j.val=16;omega)
    subst j
    have e:(fun i : Fin 17=>A i 16)=0 := by
      funext i;apply strict;change i.val≤16;omega
    rw [Matrix.vecMul_apply]
    change b ⬝ᵥ (fun i : Fin 17=>A i 16)=p 16
    rw [e,dotProduct_zero]
    exact (show p 16=0 by change v (pids[16]!)=0;rw [finalWeightGates.2.2.2.2.2.2,zero_V]).symm

theorem order_one : RKResearch.HasOrder 1 A b := by
  intro t h
  cases t with
  | leaf =>simpa [RKResearch.FiniteRootedTree.factorial,RKResearch.Φ] using weight_normalized
  | butcherProduct a c =>
    change a.order.val+c.order.val≤1 at h
    have h1 : 0<a.order.val := a.order.property
    have h2 : 0<c.order.val := c.order.property
    omega
#print axioms weight_normalized
#print axioms ordinary_adjoint
#print axioms order_one
end ERKPhysical
