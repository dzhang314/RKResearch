
module

public import ActiveStairInterface
public import CloneModeClosure

@[expose] public section

namespace ERKPhysical.BetaTables
open ERKEndpoint ERKEndpoint.Reviewed RKResearch
open ClockMesh NativeScalar HeadBasis Cards NativeOrdinary
open scoped Matrix

theorem actualStaircase :
    (∀ m,1≤m→m≤3→Pays PActive (baseOn m) (scalarModel m) 8) ∧
    (∀ m,1≤m→m≤2→Pays PActive (xOn m) (scalarModel m) 9) ∧
      Pays PActive (yOn 1) (scalarModel 1) 10 := by
  exact staircase_14_15_16 PActive cActive primitiveSmallActive baseOn xOn yOn TOn LOn DXOn DYOn
    (fun n:Nat=>(n:ℝ)) scalarModel (fun m=>qβ 0 (m+1) 13) gammaBaseβ gammaXβ gammaYβ
    (alphaβ 0) (alphaβ 1) (v 3) (xFresh 0) (xFresh 1) 1 kappaXβ kappaYβ
    (etaRead 0) (etaRead 1) modelUnary modelComplement stageBase6 stageThetaBase stageThetaAdj
    stageThetaLeaf stageLamNull stageBaseAdj stageBaseLeaf stageXBase stageXAdj stageXLeafClock
    (fun _ _=>rfl) stageXWeightedAdj stageXWeightedLeaf stageYBase stageYAdj stageYLeafClock
    (fun _ _=>rfl) stageYWeightedAdj stageYWeightedLeaf

theorem actualShiftedTen : ShiftedTen := by
  intro t ht
  let u := fromRK t
  have hu : toRK u=t := to_from t
  have so : u.order=(t.order:ℕ) := by rw [←ord,hu]
  have h := actualStaircase.2.2 u (by omega)
  change yOn 1 (fun i=>Tree.profile (PActive i) u)=scalarModel 1 u.order at h
  rw [yOn_eq 1 (by decide) (by decide),profileReadActive _ (q2Supported 1 (by decide) (by decide)),
    pβ_literal,allProfile,hu,modelFirstBeta u.order u.order_pos,so] at h
  exact h

/-- Literal physical real 17-stage ordinary order eleven, with the
size-twelve failure certified by the same algebraic root. -/
theorem exactOrdinary17_11 : HasOrder 11 A b ∧ ¬HasOrder 12 A b :=
  exact_order11_from_shifted actualShiftedTen

#print axioms actualStaircase
#print axioms actualShiftedTen
#print axioms exactOrdinary17_11
end ERKPhysical.BetaTables

