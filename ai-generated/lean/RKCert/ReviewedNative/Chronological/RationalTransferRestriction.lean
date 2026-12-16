module

public import RKCert.ReviewedNative.Chronological.TranslatedChainStarts

public section

/-! # Base-change commuting observations and restrict a pencil transfer -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix

variable {K ι ι' κ κ' β : Type*} [Field K]
  [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype β]

/-- A constant projection preserves the quotient/primitive shift
equation with literally the same G. A clock discrepancy remains as
the transported constant correction applied to the original state. -/
theorem rationalTransfer_restrict_with_correction
    (Q T D : Matrix κ ι K) (Q' T' D' : Matrix κ' ι' K)
    (P : Matrix ι' ι K) (L : Matrix κ' κ K) (C : Matrix κ' ι K)
    (q : Q'*P = L*Q) (t : T'*P+C = L*T) (d : D'*P = L*D)
    (a : K) (z : RatFunc K) (U : Matrix ι β (RatFunc K)) (G : Matrix β β (RatFunc K))
    (pencil : (T.map (algebraMap K (RatFunc K)))*U =
      z • ((D.map (algebraMap K (RatFunc K)))*U))
    (transfer : (Q.map (algebraMap K (RatFunc K)))*(U.map (parameterShift a))*G =
      (T.map (algebraMap K (RatFunc K)))*U) :
    let V := (P.map (algebraMap K (RatFunc K)))*U
    (T'.map (algebraMap K (RatFunc K)))*V + (C.map (algebraMap K (RatFunc K)))*U = z • ((D'.map (algebraMap K (RatFunc K)))*V) ∧
      (Q'.map (algebraMap K (RatFunc K)))*(V.map (parameterShift a))*G =
        (T'.map (algebraMap K (RatFunc K)))*V + (C.map (algebraMap K (RatFunc K)))*U := by
  let τ := algebraMap K (RatFunc K)
  let σ := (parameterShift a).toRingHom
  let V := (P.map τ)*U
  have cq : Q'.map τ * P.map τ = L.map τ * Q.map τ := by
    simp only [← Matrix.map_mul,q]
  have ct : T'.map τ * P.map τ + C.map τ = L.map τ * T.map τ := by
    simp only [← Matrix.map_mul]
    calc
      _ = (T'*P+C).map τ := by
        ext i j
        exact (map_add τ _ _).symm
      _ = _ := congrArg (fun A : Matrix κ' ι K => A.map τ) t
  have cd : D'.map τ * P.map τ = L.map τ * D.map τ := by
    simp only [← Matrix.map_mul,d]
  have const : (P.map τ).map σ = P.map τ := by
    ext i j
    exact (parameterShift a).commutes (P i j)
  have clock : T'.map τ * V + C.map τ * U = L.map τ * (T.map τ * U) := by
    change T'.map τ * (P.map τ * U) + C.map τ * U = _
    rw [← Matrix.mul_assoc,← Matrix.add_mul,ct,Matrix.mul_assoc]
  constructor
  · change T'.map τ * V + C.map τ * U = z • (D'.map τ * V)
    rw [clock,pencil,Matrix.mul_smul,← Matrix.mul_assoc,← cd,Matrix.mul_assoc]
  · change Q'.map τ * (V.map σ) * G = T'.map τ * V + C.map τ * U
    change Q.map τ * (U.map σ) * G = T.map τ * U at transfer
    calc
      Q'.map τ * (V.map σ) * G = L.map τ * (Q.map τ * U.map σ * G) := by
        change Q'.map τ * ((P.map τ * U).map σ) * G = _
        rw [Matrix.map_mul,const,← Matrix.mul_assoc (Q'.map τ) (P.map τ),cq]
        simp only [Matrix.mul_assoc]
      _ = L.map τ * (T.map τ * U) := by rw [transfer]
      _ = _ := clock.symm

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
  intro V
  have h := rationalTransfer_restrict_with_correction Q T D Q' T' D' P L 0 q
    (by simpa only [add_zero] using t) d a z U G pencil transfer
  have zero : (0 : Matrix κ' ι K).map (algebraMap K (RatFunc K))=0 := by
    ext i j
    change (algebraMap K (RatFunc K)) (0:K)=0
    exact map_zero (algebraMap K (RatFunc K))
  simpa only [zero,Matrix.zero_mul,add_zero] using h

end RKResearch.Certified.Graded.Chronological
