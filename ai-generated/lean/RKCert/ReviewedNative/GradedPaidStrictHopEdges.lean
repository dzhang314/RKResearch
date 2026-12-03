module

public import RKCert.ReviewedNative.SDIRK8AcceleratedPaidTrace
public import RKCert.ReviewedNative.GradedSupportWordScan

@[expose] public section

/-! Expose the first or final strict action of a genuine paid sandwich
on the original matrix. Neither end is normalized. -/
namespace RKResearch.Certified.Graded.DepthEight.Accelerated
open GradedPathHeight.Words ShiftedWords ShiftedProbes
open scoped Matrix
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K}

theorem trace_first_hop (o : HasOrder 8 A b) (g t u : K) (w : List (Letter K)) (cap : w.length≤2) :
    trace g t u (.hop g::w)=low A b g u ⬝ᵥ run A w (fw (edgeMatrix A g) 1 (high A g t)) := by
  rw [←trace_true o _ _ _ _ (by simp only [List.length_cons];omega)]
  change low A b g u ⬝ᵥ run A w (act A (.hop g) (high A g t))=_
  rw [act_hop]

theorem trace_final_hop (o : HasOrder 8 A b) (g t u : K) (w : List (Letter K)) (cap : w.length≤2) :
    trace g t u (w++[.hop g])=bw (edgeMatrix A g) 1 (low A b g u) ⬝ᵥ run A w (high A g t) := by
  rw [←trace_true o _ _ _ _ (by rw [List.length_append];change w.length+1≤3;omega)]
  rw [←read_run,read_append_run,read_run]
  change low A b g u ⬝ᵥ act A (.hop g) (run A w (high A g t))=_
  rw [act_hop,fw,bw,Matrix.dotProduct_mulVec]

theorem trace_pair_hop (o : HasOrder 8 A b) (g t u : K) :
    trace g t u [.hop g,.hop g]=bw (edgeMatrix A g) 1 (low A b g u) ⬝ᵥ fw (edgeMatrix A g) 1 (high A g t) := by
  have p:=trace_final_hop o g t u [.hop g] (by change 1≤2;decide)
  change trace g t u [.hop g,.hop g]=_ ⬝ᵥ act A (.hop g) (high A g t) at p
  rw [act_hop] at p
  exact p

end RKResearch.Certified.Graded.DepthEight.Accelerated
