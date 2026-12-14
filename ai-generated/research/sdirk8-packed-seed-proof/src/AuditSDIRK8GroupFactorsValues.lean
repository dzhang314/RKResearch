module

public import RKCert.ReviewedNative.SDIRK8ACWordWitnessConstructCore

public section

namespace RKResearch.Certified.SDIRK8ACWordWitness.ConstructorInternal

open IntegerPolyRootReplay IntegerPolyRootReplay.RationalResidue

private theorem eval_suffix_product {K : Type*} [Field K] [CharZero K] {y : K}
    (root : eval P y = 0) (ps : List QP) :
    qEval (suffixes ps).1 y = (ps.map (fun p => qEval p y)).prod := by
  induction ps with
  | nil => exact eval_one
  | cons a ps ih =>
    cases hs : suffixes ps with
    | mk v buf =>
      have hv : qEval v y = (ps.map (fun p => qEval p y)).prod := by
        simpa only [hs] using ih
      simp only [suffixes, hs, qmul, eval_mulQ root, hv, List.map_cons, List.prod_cons]

/-- Interpret the constructor's actual running reciprocals. The
hypothesis is an evaluated product, not a claim about its old Bool guard. -/
theorem eval_groupFactors_values {K : Type*} [Field K] [CharZero K] {y : K}
    (root : eval P y = 0) (ps : List QP) (u : QP)
    (paid : qEval u y * (ps.map (fun p => qEval p y)).prod = 1) :
    (groupFactors (suffixes ps).2 u).map (fun p => qEval p y) =
      ps.map (fun p => (qEval p y)⁻¹) := by
  induction ps generalizing u with
  | nil => rfl
  | cons a ps ih =>
    cases hs : suffixes ps with
    | mk v buf =>
      have hv : qEval v y = (ps.map (fun p => qEval p y)).prod := by
        simpa only [hs] using eval_suffix_product root ps
      have hpay : qEval u y * (qEval a y * qEval v y) = 1 := by
        simpa only [hv, List.map_cons, List.prod_cons] using paid
      have ha : qEval a y * qEval (qmul u v) y = 1 := by
        rw [qmul, eval_mulQ root]
        calc
          _ = qEval u y*(qEval a y*qEval v y) := by ac_rfl
          _ = 1 := hpay
      have hn : qEval a y ≠ 0 := by
        intro hz
        simp only [hz, zero_mul, zero_ne_one] at ha
      have he : qEval (qmul u v) y = (qEval a y)⁻¹ := by
        apply mul_left_cancel₀ hn
        rw [mul_inv_cancel₀ hn]
        exact ha
      have ht : qEval (qmul u a) y * (ps.map (fun p => qEval p y)).prod = 1 := by
        rw [qmul, eval_mulQ root, mul_assoc, ← hv]
        exact hpay
      have htail : (groupFactors buf (qmul u a)).map (fun p => qEval p y) =
          ps.map (fun p => (qEval p y)⁻¹) := by
        simpa only [hs] using ih (qmul u a) ht
      simp only [suffixes, hs, groupFactors, List.map_cons, he, htail]

end RKResearch.Certified.SDIRK8ACWordWitness.ConstructorInternal
