module

public import ERKAffineTailProduct

@[expose] public section

/-! # Matrix diagonal transport on a genuine two-tail affine graph -/
namespace RKResearch.Certified.Graded.Reverse

noncomputable section
variable {K : Type*} [Field K] {n : ℕ}

private theorem coord_read (j : Fin n) (u : Fin n→K) : row (coordinate j) u=u j := by
  rw [row_apply,dotProduct_comm,←row_apply,row_coordinate]

/-- If the original clock is itself exactly copied, and the two
affine anchor clocks agree, the copied graph intertwines every
scalar function of the original diagonal. Literal copy terminals
need not share the other affine chart’s clock. -/
theorem affine_tail_copy_diag_transport
    (a d : Fin n) (θ : K) (choice : Sum (Fin n) K) (c : Fin (n+2)→K)
    (same : c (pairIn a)=c (pairIn d))
    (mark : linearTailCopy (affineReadbackRow a d θ) (affineTailTerminalReadback a d choice)
      (prefixRestrict (pairPrefixBound n) c)=c)
    (f : K→K) (u : Fin n→K) :
    let P := affineReadbackRow a d θ
    let T := affineTailTerminalReadback a d choice
    linearTailCopy P T (diag (fun j=>f (c (pairIn j))) u)=
      diag (fun j=>f (c j)) (linearTailCopy P T u) := by
  let P := affineReadbackRow a d θ
  let T := affineTailTerminalReadback a d choice
  have eqP : c (pairPenult n)=c (pairIn a) := by
    have e := congrFun mark (pairPenult n)
    simp only [linearTailCopy_penult,affineReadbackRow_at,prefixRestrict_apply,←same,
      sub_self,mul_zero,add_zero] at e
    exact e.symm
  funext i
  refine Fin.lastCases ?_ (fun j=>?_) i
  · cases choice with
    | inl j =>
      have e := congrFun mark (pairLast n)
      simp only [linearTailCopy_last,affineTailTerminalReadback,coord_read,prefixRestrict_apply] at e
      change linearTailCopy P (coordinate j) (diag (fun j=>f (c (pairIn j))) u) (pairLast n)=
        diag (fun j=>f (c j)) (linearTailCopy P (coordinate j) u) (pairLast n)
      simp only [linearTailCopy_last,diag_apply,coord_read,←e]
    | inr α =>
      have e := congrFun mark (pairLast n)
      simp only [linearTailCopy_last,affineTailTerminalReadback,affineReadbackRow_at,
        prefixRestrict_apply,←same,sub_self,mul_zero,add_zero] at e
      change linearTailCopy P (affineReadbackRow a d α) (diag (fun j=>f (c (pairIn j))) u) (pairLast n)=
        diag (fun j=>f (c j)) (linearTailCopy P (affineReadbackRow a d α) u) (pairLast n)
      simp only [linearTailCopy_last,diag_apply,affineReadbackRow_at,←same,←e]
      ring
  · refine Fin.lastCases ?_ (fun j=>?_) j
    · change linearTailCopy P T (diag (fun j=>f (c (pairIn j))) u) (pairPenult n)=
        diag (fun j=>f (c j)) (linearTailCopy P T u) (pairPenult n)
      simp only [linearTailCopy_penult,diag_apply,P,affineReadbackRow_at,←same,eqP]
      ring
    · change linearTailCopy P T (diag (fun j=>f (c (pairIn j))) u) (pairIn j)=
        diag (fun j=>f (c j)) (linearTailCopy P T u) (pairIn j)
      simp only [linearTailCopy_left,diag_apply]

/-- The strict triangular one-coordinate coordinate change also
intertwines every such diagonal on the retained coordinates. -/
theorem affine_mix_diag_transport (a d : Fin n) (μ : K) (c : Fin n→K)
    (same : c a=c d) (f : K→K) (u : Fin n→K) :
    affineCoordinateMix a d μ (diag (fun i=>f (c i)) u)=
      diag (fun i=>f (c i)) (affineCoordinateMix a d μ u) := by
  funext i
  by_cases e : i=d
  · subst i
    simp only [affineCoordinateMix_at,diag_apply,same]
    ring
  · simp only [affineCoordinateMix_off a d μ _ e,diag_apply]

#print axioms affine_tail_copy_diag_transport
#print axioms affine_mix_diag_transport

end
end RKResearch.Certified.Graded.Reverse
