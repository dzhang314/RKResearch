module

public import Concrete
public import ContextRead

/-! The independently checked polynomial/root tape follows the genuine
signed transpose and clock multiplication at each relevant word. -/

@[expose] public section
namespace ERK12Native.Attach
open RKResearch RawFold PhysicalSource SourceBudget Finset
open scoped Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 15000
variable {v s : ℝ} (r : RootAt v s)

theorem stateMatches
    (rec : Word→List Recipe)
    (cert : ∀ w, w.length≤5 → weightedStep memo supports w (rec w)=true)
    (w : Word) (hw : w.length≤6) (j : Fin 20) :
    Qval (v:=v) (s:=s) w j.val = W v s j * (model r).ctx w j := by
  induction w generalizing j with
  | nil => simp [Model.ctx,W]
  | cons x w ih =>
    have hw' : w.length≤5 := by simp only [List.length_cons] at hw; omega
    cases x with
    | false =>
      rw [q_clock r _ _ (by omega) j.isLt,ih (by omega)]
      change C v s j*(W v s j*(model r).ctx w j)=W v s j*(C v s j*(model r).ctx w j)
      ring
    | true =>
      rw [q_primitive r _ _ hw' j.isLt (rec w) (cert w hw')]
      obtain ⟨hn,hb,hzero⟩ := col_ok j.val j.isLt
      rw [support_sum 20 (supports j.val)
        (fun i => (tail i j.val).value v s*Qval (v:=v) (s:=s) w i)
        hn hb (fun i hi hs => by rw [col_tail_zero r i j.val hi j.isLt hs,zero_mul])]
      change (∑ i : Fin 20,T v s i j * Qval (v:=v) (s:=s) w i.val) =
        W v s j*((L v s *ᵥ (model r).ctx w) j)
      rw [Matrix.mulVec_apply_eq_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [ih (by omega) i]
      calc
        T v s i j*(W v s i*(model r).ctx w i) =
            (W v s i*T v s i j)*(model r).ctx w i := by ring
        _ = W v s j*(L v s j i*(model r).ctx w i) := by rw [←weighted_L r]; ring

theorem moments_actual (j : Nat) (hj : j<12) :
    ((model r).b ⬝ᵥ fun i => ((model r).c i)^j) = 1/(j+1:ℕ) := by
  have h := scalar_raw r j hj
  change (∑ i : Fin 20,(tailWeight i.val).value v s*((rawClock i.val).value v s)^j)=_
  rw [finite_list 20 (fun i=>(tailWeight i).value v s*((rawClock i).value v s)^j)]
  simpa only [real_nat_int] using h

end ERK12Native.Attach
#print axioms ERK12Native.Attach.stateMatches
