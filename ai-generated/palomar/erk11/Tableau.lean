module

public import Material
public import BindGraph
public import RKResearch.ERK
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
namespace ERKPhysical
open scoped Matrix
open ERKShort Finset
theorem literal_V {i : Nat} (n : Int) (hk : kind i=0) (hc : qc i (left i)=(n,1)) : v i=(n:ℝ) := by
  rw [v,valAt.eq_1]
  change exprAt i (kind i) (left i) (right i) _ _ = _
  rw [hk];simp [exprAt,hc]
theorem zero_V : v zeroId=0 := by exact_mod_cast literal_V (i:=zeroId) 0 (by decide +kernel) (by decide +kernel)
theorem one_V : v oneId=1 := by exact_mod_cast literal_V (i:=oneId) 1 (by decide +kernel) (by decide +kernel)
theorem minus_V : v minusId= -1 := by exact_mod_cast literal_V (i:=minusId) (-1) (by decide +kernel) (by decide +kernel)
theorem twelve_V : v twelveId=12 := by exact_mod_cast literal_V (i:=twelveId) 12 (by decide +kernel) (by decide +kernel)

private theorem directAdd {i a b : Nat} (h : instOK 2 i a b=true) : v i=v a+v b := by
  obtain ⟨hk,ha,hb,he⟩:=of_decide_eq_true h
  rw [v,valAt.eq_1]
  change exprAt i (kind i) (left i) (right i) _ _ = _
  rcases he with ⟨ha',hb'⟩|⟨hb',ha'⟩ <;> simp only [hk,ha',hb',exprAt,dif_pos ha,dif_pos hb,v]
  ring
private theorem directMul {i a b : Nat} (h : instOK 4 i a b=true) : v i=v a*v b := by
  obtain ⟨hk,ha,hb,he⟩:=of_decide_eq_true h
  rw [v,valAt.eq_1]
  change exprAt i (kind i) (left i) (right i) _ _ = _
  rcases he with ⟨ha',hb'⟩|⟨hb',ha'⟩ <;> simp only [hk,ha',hb',exprAt,dif_pos ha,dif_pos hb,v]
  ring

theorem add_sound {i a b : Nat} (h : addOK i a b=true) : v i=v a+v b := by
  simp only [addOK, Bool.or_eq_true] at h
  rcases h with h|h
  · exact directAdd h
  · rcases of_decide_eq_true h with ⟨ha,he⟩|⟨hb,he⟩ <;> subst_vars <;> simp [zero_V]
theorem mul_sound {i a b : Nat} (h : mulOK i a b=true) : v i=v a*v b := by
  simp only [mulOK, Bool.or_eq_true] at h
  rcases h with h|h
  · exact directMul h
  · rcases of_decide_eq_true h with ⟨ha|hb,he⟩|⟨ha,he⟩|⟨hb,he⟩ <;> subst_vars <;> simp [zero_V,one_V]

noncomputable def A : Matrix (Fin 17) (Fin 17) ℝ := fun i j=>v (af i.val j.val)
noncomputable def b : Fin 17→ℝ := fun i=>v (idsB[i.val]!)
theorem strict : RKResearch.ERK A := by
  intro i j hij
  have h : ¬j.val < i.val := Nat.not_lt.mpr hij
  simpa [A,af,h] using zero_V

private theorem sum_rows (i : Fin 17) : ∀ j,j≤17 →
    v (sf i.val j) = ∑ u∈Finset.range j,v (af i.val u) := by
  intro j;induction j with
  | zero =>
    intro _;rw [(graphRows i.val i.isLt).2.2.2.2.1,zero_V];simp
  | succ j ih =>
    intro hj
    have hh:=List.all_eq_true.mp (graphRows i.val i.isLt).1 ⟨j,show j<17 by omega⟩ (List.mem_finRange _)
    rw [add_sound hh,ih (by omega),Finset.sum_range_succ]
theorem actual_clock (i : Fin 17) : (A *ᵥ 1) i=v (idsC[i.val]!) := by
  have hh:=sum_rows i 17 (by decide)
  rw [(graphRows i.val i.isLt).2.2.2.2.2.1] at hh
  rw [Matrix.mulVec_apply_eq_sum];simp only [A,Pi.one_apply,mul_one]
  exact (Fin.sum_univ_eq_sum_range (fun u : Nat => v (af i.val u)) 17).trans hh.symm

private theorem power_state (i : Fin 17) (hi : (idsB[i.val]!)≠zeroId) : ∀ k,k≤11 →
    v (pf i.val k)=v (idsC[i.val]!)^k := by
  intro k;induction k with
  | zero =>intro _;rw [(graphRows i.val i.isLt).2.2.2.2.2.2,one_V];simp
  | succ k ih =>
    intro hk
    have hh0:=((graphRows i.val i.isLt).2.1).resolve_left hi
    have hh:=List.all_eq_true.mp hh0 ⟨k,show k<11 by omega⟩ (List.mem_finRange _)
    rw [mul_sound hh,ih (by omega),pow_succ]
private theorem term_state (i : Fin 17) :
    v (tid[i.val]!)=v (idsB[i.val]!)*v (idsC[i.val]!)^11 := by
  rw [mul_sound (graphRows i.val i.isLt).2.2.1]
  by_cases h : idsB[i.val]! = zeroId
  · rw [h,zero_V];simp
  · rw [power_state i h 11 (by decide)]
private theorem weighted_state : ∀ j,j≤17 →
    v (wid[j]!)=∑ i∈Finset.range j,v (idsB[i]!)*v (idsC[i]!)^11 := by
  intro j;induction j with
  | zero =>intro _;rw [finalGates.1,zero_V];simp
  | succ j ih =>
    intro hj
    let ix : Fin 17 := ⟨j,by omega⟩
    have hh:=(graphRows j ix.isLt).2.2.2.1
    rw [add_sound hh,ih (by omega),Finset.sum_range_succ,term_state ix]
/-- The certified next-bush register is the actual matrix/order test of the
concrete strict method, including all rough zero weights and genuine stage clocks. -/
theorem actual_bush : v idBush=(12:ℝ)*(b ⬝ᵥ (A *ᵥ 1)^11)-1 := by
  rw [add_sound finalGates.2.2,mul_sound finalGates.2.1,twelve_V,minus_V,weighted_state 17 (by decide)]
  have ee : b ⬝ᵥ (A *ᵥ 1)^11=∑ i∈Finset.range 17,v (idsB[i]!)*v (idsC[i]!)^11 := by
    unfold dotProduct;simp only [b,Pi.pow_apply,actual_clock]
    exact Fin.sum_univ_eq_sum_range (fun u : Nat=>v (idsB[u]!)*v (idsC[u]!)^11) 17
  rw [ee];ring
theorem not_order_twelve : ¬RKResearch.HasOrder 12 A b := by
  intro h
  have t:=h.hasQuadratureOrder (k:=11) (by decide)
  change (12:ℝ)*(b ⬝ᵥ (A *ᵥ 1)^11)=1 at t
  have hh:=raw_next_guard.2
  rw [actual_bush,t] at hh
  norm_num at hh
#print axioms strict
#print axioms actual_bush
#print axioms not_order_twelve
end ERKPhysical
