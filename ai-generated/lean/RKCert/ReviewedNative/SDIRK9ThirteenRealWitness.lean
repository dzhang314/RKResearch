module

public import RKCert.ReviewedNative.SDIRK9GradedActualShape
public import RKCert.ReviewedNative.SDIRK9GradedActualPairData
public import RKCert.ReviewedNative.SDIRK9GradedActualRows
public import RKCert.ReviewedNative.SDIRK9GradedPhysicalBank
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! The thirteen original rows of the strict real order-nine construction.
The two common field generators are chosen once. Within each quadratic
stage pair the smaller root is used first; roots in different pairs need
not be distinct. -/
namespace RKResearch.Certified.SDIRK9Graded
open SDIRK9ThirteenPhysicalLayout SDIRK9ActualReal DirectedRatBox
open scoped Matrix

noncomputable def archivedA (q z : ℝ) (u v : Fin 5→ℝ) : Matrix (Fin 13) (Fin 13) ℝ :=
  literalA u v (scalar q z actualSymbols.gamma) (strictPart actualSymbols (scalar q z))

noncomputable def archivedB (q z : ℝ) (u v : Fin 5→ℝ) : Fin 13→ℝ :=
  literalB u v (siteOutput actualSymbols (scalar q z))

theorem base_number : ∀ i : Fin 5,pairBase i=actualBase i := by decide +kernel

theorem diagonal_horner (q : ℝ) :
    IntegerPolyRootReplay.eval SDIRK9DualFitPilot.modulus q=ratHorner diagonalPoly q := by
  norm_num [IntegerPolyRootReplay.eval,SDIRK9DualFitPilot.modulus,diagonalPoly,ratHorner,horner]

theorem cubic_horner (z : ℝ) : z^3-6*z^2+3*z+4=ratHorner cubicPoly z := by
  norm_num [cubicPoly,ratHorner,horner]; ring

theorem archived_hasOrder (q z : ℝ) (u v : Fin 5→ℝ) (dq : ratHorner diagonalPoly q=0)
    (dz : ratHorner cubicPoly z=0) (live : ∀ i,u i≠v i)
    (hs : ∀ i,u i+v i=realValue (pairSum (pairIndex i)) q z)
    (hp : ∀ i,u i*v i=realValue (pairProd (pairIndex i)) q z) :
    HasOrder 9 (archivedA q z u v) (archivedB q z u v) := by
  have P:=actual_paid q z ((diagonal_horner q).trans dq) ((cubic_horner z).trans dz)
  apply P.actual_order (true_seed P.zero P.unit) u v live _ _ _ _ (decomposed _ _)
  · intro i
    exact (hp i).trans (by simpa only [pairPValue,base_number] using (true_pair_values q z i).1)
  · intro i
    exact (hs i).trans (by simpa only [pairSValue,base_number] using (true_pair_values q z i).2)

theorem archived_common_diagonal (q z : ℝ) (u v : Fin 5→ℝ)
    (dq : ratHorner diagonalPoly q=0) (i : Fin 13) : archivedA q z u v i i=(7*q+2)⁻¹ :=
  (literal_diagonal u v _ _ (true_block_strict (zero_scalar q z)) i).trans
    (gamma_scalar q z ((diagonal_horner q).trans dq))

theorem archived_zero_above (q z : ℝ) (u v : Fin 5→ℝ)
    {i j : Fin 13} (h : i<j) : archivedA q z u v i j=0 :=
  literal_strict_above u v _ _ (true_block_strict (zero_scalar q z)) h

theorem exists_archived_real_order_nine :
    ∃ (q z : ℝ) (u v : Fin 5→ℝ), Encloses qBox q ∧ Encloses zBox z ∧
      0<(7*q+2)⁻¹ ∧ (∀ i,u i<v i) ∧
      (∀ i : Fin 13,archivedA q z u v i i=(7*q+2)⁻¹) ∧
      (∀ i j : Fin 13,i<j→archivedA q z u v i j=0) ∧
      HasOrder 9 (archivedA q z u v) (archivedB q z u v) := by
  obtain ⟨q,z,hq,hz,dq,dz,pos,split⟩:=exists_actual_real_split
  let u (i : Fin 5):=Classical.choose (split (pairIndex i))
  let v (i : Fin 5):=Classical.choose (Classical.choose_spec (split (pairIndex i)))
  have h (i : Fin 5) : u i<v i ∧ u i+v i=realValue (pairSum (pairIndex i)) q z ∧
      u i*v i=realValue (pairProd (pairIndex i)) q z :=
    Classical.choose_spec (Classical.choose_spec (split (pairIndex i)))
  exact ⟨q,z,u,v,hq,hz,pos,fun i=>(h i).1,archived_common_diagonal q z u v dq,
    fun _ _ e=>archived_zero_above q z u v e,
    archived_hasOrder q z u v dq dz (fun i=>(h i).1.ne) (fun i=>(h i).2.1) (fun i=>(h i).2.2)⟩

end RKResearch.Certified.SDIRK9Graded
