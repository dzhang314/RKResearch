module

public import RawRows
public import RawMass
public import Physical

/-! The actually fused Fin21 tableau has the same ordinary rooted
series as the chronological Fin29 raw literal. No root equation is
needed for this fold: it is coefficientwise in both registers. -/

@[expose] public section
namespace ERK12Native.RawFold

open RKResearch Finset
open scoped Matrix

set_option maxRecDepth 15000
set_option maxHeartbeats 0

def labelFin (i : Fin 29) : Fin 21 :=
  ⟨label i.val,of_decide_eq_true (List.all_eq_true.mp code_bounds _
     (List.mem_range.mpr i.isLt))⟩

def keepFin (i : Fin 21) : Fin 29 :=
  ⟨keep i.val,of_decide_eq_true (List.all_eq_true.mp keep_bounds _
     (List.mem_range.mpr i.isLt))⟩

theorem label_keep (i : Fin 21) : labelFin (keepFin i)=i := by
  apply Fin.ext
  exact of_decide_eq_true (List.all_eq_true.mp keep_label _ (List.mem_range.mpr i.isLt))

noncomputable def rawA (v s : ℝ) : Matrix (Fin 29) (Fin 29) ℝ :=
  fun i j => (raw i.val).entry v s j.val

noncomputable def rawb (v s : ℝ) : Fin 29→ℝ :=
  fun i=>rawB.entry v s i.val

theorem raw_strict (v s : ℝ) (i j : Fin 29) (h : i≤j) : rawA v s i j=0 :=
  value_unused v s _ _ (by rw [raw_len _ i.isLt]; exact h)

private theorem fin_to_list (n : Nat) (f : Nat→ℝ) :
    (∑ i : Fin n,f i.val)=((List.range n).map f).sum := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ,List.range_succ,List.map_append,
      List.sum_append,List.map_singleton,List.sum_singleton,ih]

theorem physical_row (v s : ℝ) (i : Fin 29) (k : Fin 21) :
    (∑ j : Fin 29,if labelFin j=k then rawA v s i j else 0)
      =Physical.A v s (labelFin i) k := by
  have hi : (0:ℝ)<((raw i.val).den:ℝ) := by exact_mod_cast (raw_den _ i.isLt)
  have hk : (0:ℝ)<((Physical.row (labelFin i).val).den:ℝ) := by
    exact_mod_cast (Physical.row_positive _ (labelFin i).isLt)
  have h := (Reading.eqSound v s hi.ne' hk.ne'
      (List.all_eq_true.mp (raw_match _ i.isLt) _
        (List.mem_range.mpr k.isLt)))
  change (foldedRead (List.range 29) label (raw i.val) k.val).value v s
       =Physical.A v s (labelFin i) k at h
  let f : Nat → ℝ := fun j => if label j = k.val then (raw i.val).entry v s j else 0
  calc
    _ = ∑ j : Fin 29, f j.val := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [f,rawA,Fin.ext_iff,labelFin]
    _ = _ := by
      rw [fin_to_list 29 f]
      exact (foldedRead_value v s (List.range 29) label (raw i.val) k.val).symm.trans h

theorem physical_weights (v s : ℝ) (k : Fin 21) :
    (∑ j : Fin 29,if labelFin j=k then rawb v s j else 0)=Physical.b v s k := by
  have hden : (0:ℝ)<(rawB.den:ℝ) := by exact_mod_cast rawB_den
  have h := Reading.eqSound v s hden.ne' Physical.weights_den
      (List.all_eq_true.mp rawB_match _ (List.mem_range.mpr k.isLt))
  change (foldedRead (List.range 29) label rawB k.val).value v s=Physical.b v s k at h
  let f : Nat → ℝ := fun j => if label j = k.val then rawB.entry v s j else 0
  calc
    _ = ∑ j : Fin 29, f j.val := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [f,rawb,Fin.ext_iff,labelFin]
    _ = _ := by
      rw [fin_to_list 29 f]
      exact (foldedRead_value v s (List.range 29) label rawB k.val).symm.trans h

private noncomputable def push (β : Fin 29→ℝ) : Fin 21→ℝ :=
  fun k =>∑ j:Fin 29,if labelFin j=k then β j else 0

private theorem dot_push (β : Fin 29→ℝ) (q : Fin 21→ℝ) :
    push β ⬝ᵥ q=β ⬝ᵥ (q ∘ labelFin) := by
  calc
    _ = ∑ k : Fin 21, ∑ j ∈ Finset.univ.filter (fun j=>labelFin j=k), β j*q (labelFin j) := by
      unfold push dotProduct
      apply Finset.sum_congr rfl
      intro k _
      change ((∑ j : Fin 29, if labelFin j=k then β j else 0)*q k) = _
      rw [←Finset.sum_filter,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      rw [(Finset.mem_filter.mp hj).2]
    _ = _ := Finset.sum_fiberwise Finset.univ labelFin (fun j=>β j*q (labelFin j))

theorem mulVec_pull (v s : ℝ) (q : Fin 21→ℝ) :
    rawA v s *ᵥ (q ∘ labelFin) = (Physical.A v s *ᵥ q) ∘ labelFin := by
  funext i
  change rawA v s i ⬝ᵥ (q ∘ labelFin) = Physical.A v s (labelFin i) ⬝ᵥ q
  rw [←dot_push]
  congr 1
  funext k
  exact physical_row v s i k

theorem phi_pull (v s : ℝ) (t : FiniteRootedTree) :
    Φ t (rawA v s) = Φ t (Physical.A v s) ∘ labelFin := by
  induction t with
  | leaf => rfl
  | butcherProduct t u ht hu =>
    simp only [Φ,ht,hu,mulVec_pull]
    rfl

theorem order_iff (v s : ℝ) (p : ℕ) :
    HasOrder p (rawA v s) (rawb v s) ↔ HasOrder p (Physical.A v s) (Physical.b v s) := by
  have hs : push (rawb v s)=Physical.b v s := funext (physical_weights v s)
  simp only [HasOrder,phi_pull,←dot_push,hs]

end ERK12Native.RawFold

#print axioms ERK12Native.RawFold.order_iff
#print axioms ERK12Native.RawFold.raw_strict
