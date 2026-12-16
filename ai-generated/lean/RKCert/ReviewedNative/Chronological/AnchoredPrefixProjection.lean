module

public import RKCert.ReviewedNative.Chronological.AnchoredPrefixPrimitiveDuality
public import RKCert.ReviewedNative.Chronological.PrefixProjectionDescent
public import RKCert.ReviewedNative.Chronological.AnchoredPrefixPencil

public section

/-! # The actual prefix observation and its one-pivot correction -/

namespace RKResearch.Certified.Graded.Chronological

open Module Matrix Reverse

variable {K : Type*} [Field K] {d g c : ℕ}

/-- Deleting a nonzero pivot of an actual primitive-invisible error
preserves the whole prefix's observation and primitive modulo errors.
The new clock is the literal diagonal on the kept coordinates; its
only possible discrepancy is the displayed rank-one pivot correction. -/
theorem ResidualBand.anchored_prefix_projection_of_invisible
    (P : ResidualBand K d g) (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0) (start : 0<c) (last : c≤d+1)
    (w : Fin (d+1) → K) (hw : w∈P.W) (p : PhysicalPrefix (d+1) c)
    (invisible : w∈annih (rowGraph P.bandTransport.vecMulLinear 0 c)) :
    let I := PhysicalPrefix (d+1) c
    let ρ : (Fin (d+1) → K) →ₗ[K] (I → K) := LinearMap.funLeft K K Subtype.val
    let u := ρ w
    u p≠0 →
    let π := deleteAlong u p
    let ι := insertWithout (K := K) p
    let W := prefixErrors P.W c
    let W' := W.map π
    let M : Matrix I I K := P.primitiveMatrix.submatrix Subtype.val Subtype.val
    let X := LinearMap.mulLeft K (fun i : I => P.x i.val)
    let B' := (π.comp M.mulVecLin).comp ι
    let X' := LinearMap.mulLeft K (fun i : {i : I // i≠p} => P.x i.val.val)
    let readPivot := (u p)⁻¹ • (LinearMap.proj p : (I → K) →ₗ[K] K)
    let delta := W'.mkQ (π (X u))
    ∃ L : ((I → K) ⧸ W) ≃ₗ[K] (({i : I // i≠p} → K) ⧸ W'),
      L.toLinearMap.comp W.mkQ = W'.mkQ.comp π ∧
      L.toLinearMap.comp (prefixPrimitive P.primitiveMatrix P.W c) = (W'.mkQ.comp B').comp π ∧
      L.toLinearMap.comp (prefixClock P.x P.W c) =
        (W'.mkQ.comp X').comp π + readPivot.smulRight delta := by
  intro I ρ u nz π ι W W' M X B' X' readPivot delta
  have split : π.comp ι=LinearMap.id :=
    (deleteAlong_split u p nz).1
  have lost : π.ker=K ∙ u :=
    (deleteAlong_split u p nz).2.1
  have lostFormula (v : I → K) : v-ι (π v)=(v p/u p) • u :=
    (deleteAlong_split u p nz).2.2 v
  have primitive : M.mulVecLin u∈W := by
    have h := LinearMap.mem_ker.mp
      (P.anchored_prefix_primitive_of_invisible origin top tri start last w hw invisible)
    change W.mkQ (M.mulVecLin u)=0 at h
    exact (Submodule.Quotient.mk_eq_zero W).mp h
  have inW : u∈W := ⟨w,hw,rfl⟩
  have lostW : π.ker≤W := by
    rw [lost]
    intro v hv
    obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hv
    exact W.smul_mem s inW
  have lostB : π.ker≤W.comap M.mulVecLin := by
    rw [lost]
    intro v hv
    obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hv
    change M.mulVecLin (s • u)∈W
    rw [map_smul]
    exact W.smul_mem s primitive
  have diag : (π.comp X).comp ι=X' := by
    apply LinearMap.ext
    intro v
    funext j
    change deleteAlong u p (X (insertWithout p v)) j=P.x j.val.val*v j
    rw [deleteAlong_apply]
    change P.x j.val.val*insertWithout p v j.val -
      (P.x p.val*insertWithout p v p)*(u j.val/u p)=_
    rw [insertWithout_kept,insertWithout_pivot,mul_zero,zero_mul,sub_zero]
  have correction : (W'.mkQ.comp (π.comp X)).comp (LinearMap.id-ι.comp π) =
      readPivot.smulRight delta := by
    apply LinearMap.ext
    intro v
    change W'.mkQ (π (X (v-ι (π v))))=((u p)⁻¹*v p) • delta
    rw [lostFormula,map_smul,map_smul,map_smul,div_eq_mul_inv,mul_comm (v p)]
  obtain ⟨L,q,b,x⟩ := projected_reads_of_split π ι split W M.mulVecLin X lostW lostB
  change L.toLinearMap.comp (W.mkQ.comp X) =
    (W'.mkQ.comp ((π.comp X).comp ι)).comp π+
      (W'.mkQ.comp (π.comp X)).comp (LinearMap.id-ι.comp π) at x
  rw [diag,correction] at x
  exact ⟨L,q,b,x⟩

end RKResearch.Certified.Graded.Chronological
