module

public import CardPayout

@[expose] public section
namespace ERKPhysical
open scoped Matrix
open Finset Cards
private theorem split_readout : v 4938+v 4939=v 4902 := by
  rw [add_sound split_ops.1,add_sound split_ops.2.1,neg_sound split_ops.2.2.1,mul_sound split_ops.2.2.2.1,
      literal_rep 1 2 125 split_ops.2.2.2.2]
  norm_num;ring
private theorem regroup (f : Nat→ℝ) (h0 : f 1304=0) (h : f 4938+f 4939=f 4902) :
    (∑ i : Fin 17,f (pids[i.val]!))=∑ j : Fin 10,f (wIds[j.val]!) := by
  have l : (∑ i : Fin 17,f (pids[i.val]!))=0+f 4783+f 1304+f 1304+f 1304+f 1304+f 1304+f 4800+f 4817+f 4834+f 4851+f 4868+f 4885+f 4938+f 4939+f 4919+f 4936+f 1304 := by
    rw [Fin.sum_univ_eq_sum_range (fun j : Nat => f (pids[j]!)) 17,
      sum_range_succ (fun j : Nat=>f (pids[j]!)) 16,
      sum_range_succ (fun j : Nat=>f (pids[j]!)) 15,
      sum_range_succ (fun j : Nat=>f (pids[j]!)) 14,
      sum_range_succ (fun j : Nat=>f (pids[j]!)) 13,
      sum_range_succ (fun j : Nat=>f (pids[j]!)) 12,
      sum_range_succ (fun j : Nat=>f (pids[j]!)) 11,
      sum_range_succ (fun j : Nat=>f (pids[j]!)) 10,
      sum_range_succ (fun j : Nat=>f (pids[j]!)) 9,
      sum_range_succ (fun j : Nat=>f (pids[j]!)) 8,
      sum_range_succ (fun j : Nat=>f (pids[j]!)) 7,
      sum_range_succ (fun j : Nat=>f (pids[j]!)) 6,
      sum_range_succ (fun j : Nat=>f (pids[j]!)) 5,
      sum_range_succ (fun j : Nat=>f (pids[j]!)) 4,
      sum_range_succ (fun j : Nat=>f (pids[j]!)) 3,
      sum_range_succ (fun j : Nat=>f (pids[j]!)) 2,
      sum_range_succ (fun j : Nat=>f (pids[j]!)) 1,
      sum_range_succ (fun j : Nat=>f (pids[j]!)) 0, sum_range_zero]
    rfl
  have r : (∑ i : Fin 10,f (wIds[i.val]!))=0+f 4783+f 4800+f 4817+f 4834+f 4851+f 4868+f 4885+f 4902+f 4919+f 4936 := by
    rw [Fin.sum_univ_eq_sum_range (fun j : Nat => f (wIds[j]!)) 10,
      sum_range_succ (fun j : Nat=>f (wIds[j]!)) 9,
      sum_range_succ (fun j : Nat=>f (wIds[j]!)) 8,
      sum_range_succ (fun j : Nat=>f (wIds[j]!)) 7,
      sum_range_succ (fun j : Nat=>f (wIds[j]!)) 6,
      sum_range_succ (fun j : Nat=>f (wIds[j]!)) 5,
      sum_range_succ (fun j : Nat=>f (wIds[j]!)) 4,
      sum_range_succ (fun j : Nat=>f (wIds[j]!)) 3,
      sum_range_succ (fun j : Nat=>f (wIds[j]!)) 2,
      sum_range_succ (fun j : Nat=>f (wIds[j]!)) 1,
      sum_range_succ (fun j : Nat=>f (wIds[j]!)) 0, sum_range_zero]
    rfl
  rw [l,r,h0];linarith only [h]
theorem shifted_mass : p ⬝ᵥ 1=1/2 := by
  unfold dotProduct;simp only [Pi.one_apply,mul_one,p]
  rw [regroup v zero_V split_readout];exact scalar_mass
theorem first_moment : b ⬝ᵥ (A *ᵥ 1)=1/2 := by
  rw [Matrix.dotProduct_mulVec,ordinary_adjoint,shifted_mass]
theorem last_p_zero : p 16=0 := by change v (pids[16]!)=0;rw [finalWeightGates.2.2.2.2.2.2,zero_V]
theorem terminal_clock : (A *ᵥ 1) 16=1 := by
  let c:=A *ᵥ (1:Fin 17→ℝ)
  let d (i:Fin 17):=b i*(1-c i)-p i
  have old (i:Fin 17) (hne:i≠16) : d i=0 := by
    have hlt : i.val<16 := by
      by_contra! h
      exact hne (Fin.ext (by change i.val=16;omega))
    exact sub_eq_zero.mpr (old_complement i hlt)
  have single : ∑ i,d i=d 16 := sum_eq_single 16 (fun j _ h=>old j h) (by simp)
  have total : (∑ i,d i)=(b ⬝ᵥ 1)-(b ⬝ᵥ c)-(p ⬝ᵥ 1) := by
    simp only [dotProduct,Pi.one_apply,mul_one,d,←sum_sub_distrib]
    apply sum_congr rfl;intro i _;ring
  rw [weight_normalized,first_moment,shifted_mass,single] at total
  change b 16*(1-(A *ᵥ 1) 16)-p 16=1-1/2-1/2 at total
  rw [last_p_zero] at total
  have hz:b 16*(1-(A *ᵥ 1) 16)=0 := by linarith
  have hc:= (mul_eq_zero.mp hz).resolve_left final_weight_ne
  linarith
theorem full_complement (j:Fin 17) : b j*(1-(A *ᵥ 1) j)=p j := by
  by_cases h:j.val<16
  · exact old_complement j h
  · have e:j=(16:Fin 17):=Fin.ext (by change j.val=16;omega)
    rw [e,terminal_clock,last_p_zero];ring
private theorem size_one_leaf (t:RKResearch.FiniteRootedTree) (h:t.order.val≤1) :
    t=.leaf := by
  cases t with
  | leaf=>rfl
  | butcherProduct a c=>
    change a.order.val+c.order.val≤1 at h
    have h1 : 0<a.order.val:=a.order.property
    have h2 : 0<c.order.val:=c.order.property
    omega
theorem order_two : RKResearch.HasOrder 2 A b := by
  intro t ht
  cases t with
  | leaf=>simpa [RKResearch.FiniteRootedTree.factorial,RKResearch.Φ] using weight_normalized
  | butcherProduct t u=>
    change t.order.val+u.order.val≤2 at ht
    have ht0:0<t.order.val:=t.order.property
    have hu0:0<u.order.val:=u.order.property
    obtain rfl:=size_one_leaf t (by omega)
    obtain rfl:=size_one_leaf u (by omega)
    norm_num [RKResearch.FiniteRootedTree.factorial,RKResearch.Φ,first_moment]
#print axioms shifted_mass
#print axioms terminal_clock
#print axioms full_complement
#print axioms order_two
end ERKPhysical
