module

import RKCert.ReviewedNative.CausalPureFaceElimination
import Lean.Elab.Tactic.Omega

open Polynomial Matrix
open RKResearch.Certified.CausalPureFace
open RKResearch.Certified.CausalPureFace.Scalar
open RKResearch.Certified.Graded.Chronological
open RKCert.Endpoint
open scoped Matrix

#check @PrimitivePaidThrough
#check @pureFace_of_cut
#check @clockSetFace_of_cut
#check @paidFace_of_cut
#check @FaceScalars.no_frame_of_probe_faces
#print axioms dot_mulVec_eq_zero_of_cut
#print axioms markedPrimitive_read
#print axioms pureFace_of_cut
#print axioms clockSetFace_of_cut
#print axioms paidFace_of_cut
#print axioms no_common_root_of_padded_det
#print axioms FaceScalars.clear
#print axioms FaceScalars.h_ne_zero
#print axioms FaceScalars.clearedHull_eq
#print axioms FaceScalars.scalarTest_degree
#print axioms FaceScalars.scalarTest_eval
#print axioms FaceScalars.ofProbe_faces
#print axioms FaceScalars.no_frame_of_probe_faces

section BranchChecks

noncomputable section
variable {ι K : Type*} [Fintype ι] [LinearOrder ι] [Field K] [CharZero K]
  {N : Matrix ι ι K} {q c : ι → K} {M : K[X] →ₗ[K] K}

omit [CharZero K] in
private theorem degreeFactor (z : K) : ((X-C z) : K[X]).natDegree≤1 :=
  (natDegree_X_sub_C z).le

omit [CharZero K] in
private theorem degreeMul {p q : K[X]} {m n : ℕ}
    (hp : p.natDegree≤m) (hq : q.natDegree≤n) : (p*q).natDegree≤m+n :=
  natDegree_mul_le.trans (Nat.add_le_add hp hq)

/-- The old four-pool role cuts, for 0, 1 or 2 completed labels, use
exactly the same six-letter paid boundary. No order on K is needed. -/
theorem fourPoolRoleFace [DecidableEq K]
    (paid : PrimitivePaidThrough N q c M 6) (y : K) (A B : Finset K) (roles : A.card+B.card=2)
    (pivot : ι) (lower : ∀ i j, i < j → N i j=0) (diag : N pivot pivot=0)
    (earlier : ∀ i, i < pivot → c i ∈ insert 1 (insert y A))
    (later : ∀ i, pivot < i → c i ∈ insert 1 B) :
    M (nodalHull (insert 1 B) * primitiveMinusId (nodalHull (insert 1 (insert y A))))=0 := by
  apply clockSetFace_of_cut paid _ _ ?_ pivot lower diag earlier later
  have a := Finset.card_insert_le (1 : K) (insert y A)
  have b := Finset.card_insert_le y A
  have d := Finset.card_insert_le (1 : K) B
  omega

/-- The enclosing double is a mixed word, not a literal pure source.
Once the separate genuine paid equation is given, the same cut accepts
it at the second copy, even when its value at that row is nonzero. -/
theorem fourPoolEnclosingBoundary (source : ι → K) (shape : K[X]) (pivot : ι)
    (lower : ∀ i j, i < j → N i j=0) (diag : N pivot pivot=0)
    (onlyAtPivot : ∀ i, i≠pivot → source i=0) (laterUnit : ∀ i, pivot < i → c i=1)
    (paid : (fun i => q i*((X-1 : K[X]).eval (c i))) ⬝ᵥ N.mulVec source =
      M ((X-1)*primitiveMinusId shape)) :
    M ((X-1)*primitiveMinusId shape)=0 :=
  paidFace_of_cut (X-1) source paid pivot lower diag
    (fun i hi => onlyAtPivot i (ne_of_lt hi))
    (fun i hi => by simp [laterUnit i hi])

/-- The revised mono-repeat proof needs two actual chronological cuts,
not a declaration about row three. The two true scalar moments and the
single padded determinant are explicitly external receipts. -/
theorem monoRepeatFromPaidCuts
    (paid : PrimitivePaidThrough N q c M 6) (y r s t : K) (pivotR pivotS : ι)
    (lower : ∀ i j, i < j → N i j=0) (diagR : N pivotR pivotR=0) (diagS : N pivotS pivotS=0)
    (beforeR : ∀ i, i < pivotR → c i=1 ∨ c i=y)
    (afterR : ∀ i, pivotR < i → c i=1 ∨ c i=s ∨ c i=t)
    (beforeS : ∀ i, i < pivotS → c i=1 ∨ c i=y ∨ c i=r)
    (afterS : ∀ i, pivotS < i → c i=1 ∨ c i=t)
    (plain : M (((X-1)*(X-C y))*(X-C r)*(X-C s)*(X-C t))=0)
    (marked : M (X*(((X-1)*(X-C y))*(X-C r)*(X-C s)*(X-C t)))=0)
    (det : (Polynomial.sylvester
      ((FaceScalars.ofProbe M ((X-1)*(X-C y))).scalarTest M ((X-1)*(X-C y)) 0)
      ((FaceScalars.ofProbe M ((X-1)*(X-C y))).scalarTest M ((X-1)*(X-C y)) 1) 3 3).det≠0) :
    False := by
  let F : K[X] := (X-1)*(X-C y)
  have u : ((X-1) : K[X]).natDegree≤1 := by simpa only [map_one] using degreeFactor (1 : K)
  have f : F.natDegree≤2 := degreeMul u (degreeFactor y)
  have mR : ((X-1)*(X-C s)*(X-C t)).natDegree≤3 :=
    degreeMul (degreeMul u (degreeFactor s)) (degreeFactor t)
  have mS : ((X-1)*(X-C t)).natDegree≤2 := degreeMul u (degreeFactor t)
  have fS : ((X-C r)*F).natDegree≤3 := degreeMul (degreeFactor r) f
  have first : M ((X-1)*(X-C s)*(X-C t)*primitiveMinusId F)=0 :=
    pureFace_of_cut paid _ F (by omega) pivotR lower diagR
      (fun i hi => by rcases beforeR i hi with e|e <;> simp [F,e])
      (fun i hi => by rcases afterR i hi with e|e|e <;> simp [e])
  have second : M ((X-1)*(X-C t)*primitiveMinusId ((X-C r)*F))=0 :=
    pureFace_of_cut paid _ _ (by omega) pivotS lower diagS
      (fun i hi => by rcases beforeS i hi with e|e|e <;> simp [F,e])
      (fun i hi => by rcases afterS i hi with e|e <;> simp [e])
  exact FaceScalars.no_frame_of_probe_faces M F first second plain marked det

#print axioms fourPoolRoleFace
#print axioms fourPoolEnclosingBoundary
#print axioms monoRepeatFromPaidCuts

end

end BranchChecks
