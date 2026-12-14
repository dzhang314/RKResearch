module

public import AuditSDIRK8ActualDecodeAction
public import AuditSDIRK8BasisRearFit
import RKCert.ReviewedNative.LowerBorderMatrix
import Init.Data.Array.Lemmas

public section

/-! The actual five-coordinate basis inverse is obtained by decoding
four identity rows and the fifth input row. No selector arithmetic is
expanded here. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness

open ConstructorInternal
open IntegerPolyRootReplay.RationalResidue
open scoped Matrix BigOperators

private abbrev identityInput (i : ℕ) : ResidueVector :=
  vec 4 fun j => if i = j then [1] else []

private abbrev decodeInput (r : ResidueVector) : ResidueVector :=
  decode r selectedPivotInv

private abbrev decodedHead : ResidueMatrix :=
  ((List.range 4).map fun i => (decodeInput (identityInput i)).push []).toArray

private abbrev decodedTail : ResidueVector := decodeInput (selectedInputs.getD 4 #[])

private theorem getD_push_front {S : Type*} (a : Array S) (x d : S) (i : ℕ)
    (hi : i < a.size) : (a.push x).getD i d = a.getD i d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push_lt hi,
    Array.getElem?_eq_getElem hi]

private theorem getD_push_end {S : Type*} (a : Array S) (x d : S) (n : ℕ)
    (hn : a.size = n) : (a.push x).getD n d = x := by
  rw [← hn]
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push_size, Option.getD_some]

private theorem getD_map_front {S T : Type*} (f : S → T) (a : Array S) (d : S) (e : T) (i : ℕ)
    (hi : i < a.size) : (a.map f).getD i e = f (a.getD i d) := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_eq_getElem hi,
    Option.map_some, Option.getD_some]

private theorem decodedHead_size : decodedHead.size = 4 := by
  simp only [decodedHead, List.size_toArray, List.length_map, List.length_range]

private theorem basis_inv_head (i : Fin 4) :
    selectedBasisInv.getD i.val #[] = (decodeInput (identityInput i.val)).push [] := by
  change (decodedHead.push ((decodedTail.map qneg).push [1])).getD i.val #[] = _
  have hi : i.val < decodedHead.size := by rw [decodedHead_size]; exact i.isLt
  rw [getD_push_front _ _ _ _ hi]
  exact rangeMapAt _ _ _ _ i.isLt

private theorem basis_inv_tail :
    selectedBasisInv.getD 4 #[] = (decodedTail.map qneg).push [1] :=
  getD_push_end decodedHead _ _ _ decodedHead_size

private def decodeRead {K : Type*} [Field K] (y : K) (r : ResidueVector) (j : Fin 4) : K :=
  qEval (vecAt (decodeInput r) j.val) y

private def decodeIdentity {K : Type*} [Field K] (y : K) : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of fun i j => decodeRead y (identityInput i.val) j

private theorem eval_empty_entry {K : Type*} [Field K] (y : K) :
    qEval ([] : QP) y = 0 := rfl

private theorem basis_as_border {K : Type*} [Field K] (y : K) :
    evalMatrix y 5 5 selectedBasis =
      LowerBorderMatrix.extend (evalMatrix y 4 4 selectedInputs)
        (fun j => qEval (matAt selectedInputs 4 j.val) y) := by
  have read (i j : Fin 5) : matAt selectedBasis i.val j.val =
      if j.val < 4 then matAt selectedInputs i.val j.val else if i.val = 4 then [1] else [] :=
    matAt_mat i.isLt j.isLt _
  have h4 : ¬ (4 : ℕ) < 4 := lt_irrefl _
  have eq4 : (4 : ℕ) = 4 := rfl
  ext i j
  change qEval (matAt selectedBasis i.val j.val) y = _
  rw [read i j]
  refine Fin.lastCases ?_ (fun a => ?_) i
  · refine Fin.lastCases ?_ (fun b => ?_) j
    · rw [Fin.val_last, ite_eq_right h4, ite_eq_left eq4, LowerBorderMatrix.ll, eval_one]
    · rw [Fin.val_last, Fin.val_castSucc, ite_eq_left b.isLt, LowerBorderMatrix.lf]
  · refine Fin.lastCases ?_ (fun b => ?_) j
    · have ha : a.val ≠ 4 := Nat.ne_of_lt a.isLt
      simp only [Fin.val_last, Fin.val_castSucc, ite_eq_right h4, ite_eq_right ha,
        LowerBorderMatrix.fl, eval_empty_entry]
    · simp only [Fin.val_castSucc, ite_eq_left b.isLt, LowerBorderMatrix.ff, evalMatrix]

private theorem basis_inv_as_border {K : Type*} [Field K] [CharZero K] (y : K) :
    evalMatrix y 5 5 selectedBasisInv =
      LowerBorderMatrix.extend (decodeIdentity y)
        (-decodeRead y (selectedInputs.getD 4 #[])) := by
  have hs : decodedTail.size = 4 := decode_size _ _
  have hm : (decodedTail.map qneg).size = 4 := by rw [Array.size_map, hs]
  ext i j
  refine Fin.lastCases ?_ (fun a => ?_) i
  · refine Fin.lastCases ?_ (fun b => ?_) j
    · change qEval (vecAt (selectedBasisInv.getD 4 #[]) 4) y = _
      rw [basis_inv_tail]
      have hp : vecAt ((decodedTail.map qneg).push [1]) 4 = [1] :=
        getD_push_end _ _ _ _ hm
      rw [hp, LowerBorderMatrix.ll, eval_one]
    · change qEval (vecAt (selectedBasisInv.getD 4 #[]) b.val) y = _
      rw [basis_inv_tail, LowerBorderMatrix.lf]
      have hb : b.val < decodedTail.size := by rw [hs]; exact b.isLt
      have hb' : b.val < (decodedTail.map qneg).size := by rw [hm]; exact b.isLt
      have hp : vecAt ((decodedTail.map qneg).push [1]) b.val = qneg (vecAt decodedTail b.val) :=
        (getD_push_front _ _ _ _ hb').trans (getD_map_front qneg _ [] [] _ hb)
      rw [hp]
      change qEval (qscale (-1) (vecAt decodedTail b.val)) y = -qEval (vecAt decodedTail b.val) y
      simp only [eval_qscale, Rat.cast_neg, Rat.cast_one, neg_mul, one_mul]
  · refine Fin.lastCases ?_ (fun b => ?_) j
    · change qEval (vecAt (selectedBasisInv.getD a.val #[]) 4) y = _
      rw [basis_inv_head a, LowerBorderMatrix.fl]
      have hp : vecAt ((decodeInput (identityInput a.val)).push []) 4 = [] :=
        getD_push_end (decodeInput (identityInput a.val)) [] [] 4 (decode_size _ _)
      rw [hp, eval_empty_entry]
    · change qEval (vecAt (selectedBasisInv.getD a.val #[]) b.val) y = _
      rw [basis_inv_head a, LowerBorderMatrix.ff]
      have hb : b.val < (decodeInput (identityInput a.val)).size := by
        rw [show (decodeInput (identityInput a.val)).size = 4 from decode_size _ _]
        exact b.isLt
      have hp : vecAt ((decodeInput (identityInput a.val)).push []) b.val =
          vecAt (decodeInput (identityInput a.val)) b.val := getD_push_front _ _ _ _ hb
      exact congrArg (fun p : QP => qEval p y) hp

/-- The literal stored Ui and U multiply to identity at every selector root. -/
theorem eval_basis_inverse_mul_basis {K : Type*} [Field K] [CharZero K] {y : K}
    (root : IntegerPolyRootReplay.eval P y = 0) :
    evalMatrix y 5 5 selectedBasisInv * evalMatrix y 5 5 selectedBasis = 1 := by
  let A := evalMatrix y 4 4 selectedInputs
  let D := decodeIdentity y
  let w := decodeRead y (selectedInputs.getD 4 #[])
  let t (j : Fin 4) := qEval (matAt selectedInputs 4 j.val) y
  have hD : D*A = 1 := by
    ext i j
    calc
      _ = qEval (vecAt (identityInput i.val) j.val) y := by
        rw [Matrix.mul_apply]
        exact eval_actual_decode_action root (identityInput i.val) j
      _ = _ := by
        by_cases e : i = j
        · subst j
          rw [Matrix.one_apply_eq, identityInput, vecAt_vec _ _ _ i.isLt,
            ite_eq_left (rfl : i.val = i.val), eval_one]
        · have hne : i.val ≠ j.val := fun h => e (Fin.ext h)
          rw [Matrix.one_apply_ne e, identityInput, vecAt_vec _ _ _ j.isLt,
            ite_eq_right hne, eval_empty_entry]
  have hw : w ᵥ* A = t := by
    funext j
    rw [Matrix.vecMul_apply_eq_sum]
    exact eval_actual_decode_action root (selectedInputs.getD 4 #[]) j
  rw [basis_inv_as_border, basis_as_border]
  exact LowerBorderMatrix.left_inverse_of_row_decode D A w t hD hw

end RKResearch.Certified.SDIRK8ACWordWitness
