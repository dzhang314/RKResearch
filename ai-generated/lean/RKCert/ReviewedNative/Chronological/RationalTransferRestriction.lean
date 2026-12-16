module

public import RKCert.ReviewedNative.Chronological.TranslatedChainStarts

public section

/-! # Base-change commuting observations and restrict a pencil transfer -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix

variable {K ι ι' κ κ' β : Type*} [Field K]
  [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype β]

/-- Constant commuting restriction maps preserve the rational
pencil and transfer equations, with literally the same G. -/
theorem rationalTransfer_restrict
    (Q T D : Matrix κ ι K) (Q' T' D' : Matrix κ' ι' K)
    (P : Matrix ι' ι K) (L : Matrix κ' κ K)
    (q : Q'*P = L*Q) (t : T'*P = L*T) (d : D'*P = L*D)
    (a : K) (z : RatFunc K) (U : Matrix ι β (RatFunc K)) (G : Matrix β β (RatFunc K))
    (pencil : (T.map (algebraMap K (RatFunc K)))*U =
      z • ((D.map (algebraMap K (RatFunc K)))*U))
    (transfer : (Q.map (algebraMap K (RatFunc K)))*(U.map (parameterShift a))*G =
      (T.map (algebraMap K (RatFunc K)))*U) :
    let V := (P.map (algebraMap K (RatFunc K)))*U
    (T'.map (algebraMap K (RatFunc K)))*V = z • ((D'.map (algebraMap K (RatFunc K)))*V) ∧
      (Q'.map (algebraMap K (RatFunc K)))*(V.map (parameterShift a))*G =
        (T'.map (algebraMap K (RatFunc K)))*V := by
  let τ := algebraMap K (RatFunc K)
  let σ := (parameterShift a).toRingHom
  let V := (P.map τ)*U
  have cq : Q'.map τ * P.map τ = L.map τ * Q.map τ := by
    simp only [← Matrix.map_mul, q]
  have ct : T'.map τ * P.map τ = L.map τ * T.map τ := by
    simp only [← Matrix.map_mul, t]
  have cd : D'.map τ * P.map τ = L.map τ * D.map τ := by
    simp only [← Matrix.map_mul, d]
  have const : (P.map τ).map σ = P.map τ := by
    ext i j
    exact (parameterShift a).commutes (P i j)
  constructor
  · change T'.map τ * V = z • (D'.map τ * V)
    calc
      T'.map τ * V = L.map τ * (T.map τ * U) := by
        change T'.map τ * (P.map τ * U) = _
        rw [← Matrix.mul_assoc, ct, Matrix.mul_assoc]
      _ = z • (D'.map τ * V) := by
        rw [pencil, Matrix.mul_smul, ← Matrix.mul_assoc, ← cd, Matrix.mul_assoc]
  · change Q'.map τ * (V.map σ) * G = T'.map τ * V
    change Q.map τ * (U.map σ) * G = T.map τ * U at transfer
    calc
      Q'.map τ * (V.map σ) * G = L.map τ * (Q.map τ * U.map σ * G) := by
        change Q'.map τ * ((P.map τ * U).map σ) * G = _
        rw [Matrix.map_mul, const, ← Matrix.mul_assoc (Q'.map τ) (P.map τ), cq]
        simp only [Matrix.mul_assoc]
      _ = T'.map τ * V := by
        rw [transfer, ← Matrix.mul_assoc, ← ct, Matrix.mul_assoc]

end RKResearch.Certified.Graded.Chronological
