module

public import AuditSDIRK8LegacyInverse
public import AuditSDIRK8GroupFactorsValues

public section

namespace RKResearch.Certified.SDIRK8ACWordWitness.LegacyInverse

open IntegerPolyRootReplay.RationalResidue
open ConstructorInternal (allFactors factorHeads suffixes groupFactors vecAt)

/-- Exact running-factor routine called by tableau, after the evaluated
aggregate proof. This is not a theorem about guardCheck or inverseObs. -/
theorem eval_constructor_reciprocals {K : Type*} [Field K] [CharZero K] {y : K}
    (root : IntegerPolyRootReplay.eval P y = 0) :
    let ps := allFactors factorHeads.1 factorHeads.2
    (groupFactors (suffixes ps).2 groupInverse).map (fun p => qEval p y) =
      ps.map (fun p => (qEval p y)⁻¹) := by
  let ps := allFactors factorHeads.1 factorHeads.2
  have h := eval_guardProduct_mul_groupInverse root
  change qEval (prodQ P 28 ps) y * qEval groupInverse y = 1 at h
  rw [eval_prodQ root] at h
  have hp : qEval groupInverse y * (ps.map (fun p => qEval p y)).prod = 1 := by
    rw [mul_comm]
    exact h
  exact ConstructorInternal.eval_groupFactors_values root ps groupInverse hp

private theorem getD_mapped {K : Type*} [Zero K] (f : QP → K) (hf : f [] = 0)
    (ps : List QP) (i : Nat) :
    ((ps.map f)[i]?).getD 0 = f (ps.getD i []) := by
  rw [List.getD, List.getElem?_map]
  simpa only [hf] using Option.getD_map f [] ps[i]?

/-- Use the same vector lookup as tableau. Outside the factor list the
fallback is zero, and the displayed inverse formula still holds. -/
theorem eval_constructor_reciprocal_at {K : Type*} [Field K] [CharZero K] {y : K}
    (root : IntegerPolyRootReplay.eval P y = 0) (i : Nat) :
    let ps := allFactors factorHeads.1 factorHeads.2
    let rs := (groupFactors (suffixes ps).2 groupInverse).toArray
    qEval (vecAt rs i) y = (qEval (ps.getD i []) y)⁻¹ := by
  let ps := allFactors factorHeads.1 factorHeads.2
  let rs := groupFactors (suffixes ps).2 groupInverse
  change qEval (vecAt rs.toArray i) y = (qEval (ps.getD i []) y)⁻¹
  have hm : rs.map (fun p => qEval p y) = ps.map (fun p => (qEval p y)⁻¹) :=
    eval_constructor_reciprocals root
  have h := congrArg (fun ps : List K => ps[i]?.getD 0) hm
  have h0 : qEval ([] : QP) y = 0 := rfl
  have hInv0 : (qEval ([] : QP) y)⁻¹ = 0 := by rw [h0, inv_zero]
  change ((rs.map (fun p => qEval p y))[i]?).getD 0 =
    ((ps.map (fun p => (qEval p y)⁻¹))[i]?).getD 0 at h
  rw [getD_mapped _ h0, getD_mapped _ hInv0] at h
  simpa only [vecAt, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getD] using h

end RKResearch.Certified.SDIRK8ACWordWitness.LegacyInverse
