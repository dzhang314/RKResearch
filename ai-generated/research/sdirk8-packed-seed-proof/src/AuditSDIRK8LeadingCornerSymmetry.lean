module

public import AuditSDIRK8FrontPrefix
import all AuditSDIRK8BasisRearFit
import Lean.Elab.Tactic.Omega

public section

namespace RKResearch.Certified.SDIRK8ACWordWitness

open ConstructorInternal
open IntegerPolyRootReplay.RationalResidue
open scoped Matrix BigOperators

/-- The leading four-by-four block of the stored corner is symmetric as
soon as the prescribed reflected low read is symmetric. Only the stored
prefix action and gap enter; no basis inverse or rear action is used. -/
theorem eval_selected_leading_corner_symmetric {K : Type _} [Field K] [CharZero K]
    {y : K} (root : IntegerPolyRootReplay.eval P y = 0)
    (low :
      let T (i : Fin 10) (j : Fin 4) := qEval (matAt selectedInputs i.val j.val) y
      let S (i : Fin 10) (j : Fin 4) := qEval (rawWeightOf tableau i.rev) y *
        qEval (matAt selectedActions i.rev.val j.val) y
      ∀ k l : Fin 4, (∑ i, T i k*S i l) = ∑ i, T i l*S i k)
    (k l : Fin 4) :
    qEval (matAt selectedCorner k.val l.val) y =
      qEval (matAt selectedCorner l.val k.val) y := by
  let H : Fin 5 → Fin 10 := Fin.castAdd 5
  let L : Fin 5 → Fin 10 := Fin.natAdd 5
  let w (i : Fin 10) := qEval (rawWeightOf tableau i) y
  let T := evalMatrix y 10 4 selectedInputs
  let R := evalMatrix y 10 4 selectedActions
  let S : Matrix (Fin 10) (Fin 4) K := fun i j => w i.rev * R i.rev j
  let Th : Matrix (Fin 5) (Fin 4) K := fun i => T (H i)
  let Tt : Matrix (Fin 5) (Fin 4) K := fun i => T (L i)
  let Sh : Matrix (Fin 5) (Fin 4) K := fun i => S (H i)
  let St : Matrix (Fin 5) (Fin 4) K := fun i => S (L i)
  let E := evalMatrix y 5 5 selectedCross
  let G := evalMatrix y 5 4 selectedGap
  let Q : Matrix (Fin 4) (Fin 4) K :=
    (evalMatrix y 5 5 selectedCorner).submatrix Fin.castSucc Fin.castSucc
  have headRev (i : Fin 5) : (H i).rev.val = 9-i.val := by
    simp only [H, Fin.val_rev, Fin.val_castAdd]
    omega
  have tailRev (j : Fin 5) : (L j).rev = H j.rev := by
    apply Fin.ext
    simp only [L, H, Fin.val_rev, Fin.val_natAdd, Fin.val_castAdd]
    omega
  have smallRev (j : Fin 5) : j.rev.val = 4-j.val := by
    simp only [Fin.val_rev]
    omega
  have crossAt (i j : Fin 5) :
      E i j = w (L j).rev * qEval (matAt selectedPrefix j.rev.val i.val) y := by
    change qEval (matAt selectedCross i.val j.val) y =
      qEval (vecAt tableau.weights (L j).rev.val) y *
        qEval (matAt selectedPrefix j.rev.val i.val) y
    simp only [selectedCross, matAt_mat i.isLt j.isLt, qmul, eval_mulQ root,
      tailRev j, H, Fin.val_castAdd, smallRev j]
  have gapAt (i : Fin 5) (m : Fin 4) :
      G i m = Sh i m - (E*Tt) i m := by
    rw [Matrix.mul_apply]
    change qEval (matAt selectedGap i.val m.val) y =
      qEval (vecAt tableau.weights (H i).rev.val) y *
        qEval (matAt selectedActions (H i).rev.val m.val) y -
          ∑ j : Fin 5, qEval (matAt selectedCross i.val j.val) y *
            qEval (matAt selectedInputs (5+j.val) m.val) y
    rw [headRev i]
    exact eval_selected_gap root i m
  have hSh : Sh = G + E*Tt := by
    ext i m
    rw [Matrix.add_apply, gapAt, sub_add_cancel]
  have hSt : St = Eᵀ*Th := by
    ext j m
    simp only [Matrix.mul_apply, Matrix.transpose_apply, crossAt, mul_assoc, ← Finset.mul_sum]
    have hp :
        (∑ i : Fin 5, qEval (matAt selectedPrefix j.rev.val i.val) y*Th i m) =
          R (H j.rev) m := eval_selected_prefix_action root j.rev m
    change w (L j).rev * R (L j).rev m =
      w (L j).rev * ∑ i : Fin 5, qEval (matAt selectedPrefix j.rev.val i.val) y*Th i m
    rw [tailRev j, hp]
  have basisAt (i : Fin 5) (m : Fin 4) :
      evalMatrix y 5 5 selectedBasis i m.castSucc = Th i m :=
    congrArg (fun M : Matrix (Fin 5) (Fin 4) K => M i m) (basis_first_columns y)
  have hQ : Q = Thᵀ*G := by
    ext j m
    have h := congrArg (fun M : Matrix (Fin 5) (Fin 4) K => M j.castSucc m)
      (corner_first_columns root)
    simpa only [Q, G, Matrix.submatrix_apply, id_eq, Matrix.mul_apply,
      Matrix.transpose_apply, basisAt] using h
  have splitRead : Tᵀ*S = Thᵀ*Sh+Ttᵀ*St := by
    ext j m
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply] using
      (Fin.sum_univ_add (a := 5) (b := 5) (fun i => T i j*S i m))
  let C : Matrix (Fin 4) (Fin 4) K := Thᵀ*(E*Tt)
  have readForm : Tᵀ*S = Q+(C+Cᵀ) := by
    rw [splitRead, hSh, hSt, Matrix.mul_add, ← hQ]
    simp only [C, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, add_assoc]
  have readAt (j m : Fin 4) : (Tᵀ*S) j m = Q j m+(C j m+C m j) := by
    simpa only [Matrix.add_apply, Matrix.transpose_apply] using
      (congrArg (fun M : Matrix (Fin 4) (Fin 4) K => M j m) readForm)
  have h : (Tᵀ*S) k l = (Tᵀ*S) l k := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact low k l
  rw [readAt k l, readAt l k, add_comm (C l k) (C k l)] at h
  change Q k l = Q l k
  exact add_right_cancel h

end RKResearch.Certified.SDIRK8ACWordWitness
