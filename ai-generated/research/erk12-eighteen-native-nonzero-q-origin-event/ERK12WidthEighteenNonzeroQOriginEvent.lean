module
public import ERK12WidthEighteenNonzeroQLocalRead

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Polynomial RKCert.Endpoint
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- An event at the numerical origin must be a real head-only
observation and requires that Q vanish there. This is the exact
physical origin exit before any model sign comparison. -/
theorem sharp_coprime_numerator_origin_event_iff
    (A : Matrix (Fin 18) (Fin 18) K) (b w : Fin 18 → K) (Q : K[X]) (stop : Fin 18) :
    (0:K) ∈ sharpCoprimeNumeratorEvents A b w Q stop ↔
      Q.eval 0=0 ∧ ¬blockMatch (nodes A) w (sharpRawAnchoredBalanced A b) 0 stop.val := by
  rw [sharpCoprimeNumeratorEvents,mem_clock_block_event_set]
  by_cases q : Q.eval 0=0
  · rw [sharpCoprimeNumeratorEventData,ite_eq_left q]
    simp only [q,true_and]
  · have no : blockMatch (nodes A) 0 (sharpRawAnchoredBalanced A b) 0 stop.val :=
      ⟨0,Submodule.zero_mem _,fun _ _ _=>rfl⟩
    rw [sharpCoprimeNumeratorEventData,ite_eq_right q,ite_eq_left (rfl : (0:K)=0)]
    simp only [no,q,not_true_eq_false,false_and]

#print axioms sharp_coprime_numerator_origin_event_iff
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
