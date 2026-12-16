module

public import RKCert.ReviewedNative.Chronological.AnchoredPrefixProjection

public section

/-! # The shortened actual primitive kernel is the projected kernel -/

namespace RKResearch.Certified.Graded.Chronological

open Module Matrix Reverse

variable {K : Type*} [Field K] {d g c : ℕ}

/-- The pivot projection sends the entire original primitive kernel
onto the actual shortened primitive kernel. Exactly one dimension
is lost, namely the discarded primitive-invisible error line. -/
theorem ResidualBand.anchored_projected_primitive_kernel
    (P : ResidualBand K d g) (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0) (start : 0<c) (last : c≤d+1)
    (w : Fin (d+1) → K) (hw : w∈P.W) (p : PhysicalPrefix (d+1) c)
    (invisible : w∈annih (rowGraph P.bandTransport.vecMulLinear 0 c)) :
    let I := PhysicalPrefix (d+1) c
    let u : I → K := fun i => w i.val
    u p≠0 →
    let π := deleteAlong u p
    let ι := insertWithout (K := K) p
    let W := prefixErrors P.W c
    let W' := W.map π
    let M : Matrix I I K := P.primitiveMatrix.submatrix Subtype.val Subtype.val
    let Q := prefixPrimitive P.primitiveMatrix P.W c
    let Q' := W'.mkQ.comp ((π.comp M.mulVecLin).comp ι)
    Q'.ker=Q.ker.map π ∧ finrank K Q'.ker+1=finrank K W := by
  intro I u nz π ι W W' M Q Q'
  obtain ⟨L,_,hq,_⟩ :=
    P.anchored_prefix_projection_of_invisible origin top tri start last w hw p invisible nz
  have comm (v : I → K) : L (Q v)=Q' (π v) := LinearMap.congr_fun hq v
  have ⟨split,line,_⟩ := deleteAlong_split u p nz
  have onto : Function.Surjective π :=
    fun v => ⟨ι v,LinearMap.congr_fun split v⟩
  have vanish : π.ker≤Q.ker := by
    intro v hv
    apply LinearMap.mem_ker.mpr
    apply L.injective
    rw [map_zero,comm,LinearMap.mem_ker.mp hv,map_zero]; rfl
  have equal : Q'.ker=Q.ker.map π := by
    apply le_antisymm
    · intro v hv
      obtain ⟨x,rfl⟩ := onto v
      refine ⟨x,LinearMap.mem_ker.mpr ?_,rfl⟩
      apply L.injective
      rw [map_zero,comm,LinearMap.mem_ker.mp hv]; rfl
    · rintro _ ⟨v,hv,rfl⟩
      apply LinearMap.mem_ker.mpr
      rw [← comm,LinearMap.mem_ker.mp hv,map_zero]; rfl
  have dimension := (π.domRestrict Q.ker).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,← equal,LinearMap.ker_domRestrict,
    (Q.ker.equivSubtypeMap (π.ker.comap Q.ker.subtype)).finrank_eq,
    Submodule.map_comap_subtype,inf_eq_right.mpr vanish] at dimension
  have lineRank : finrank K π.ker=1 := by
    rw [line]
    exact finrank_span_singleton (fun eq => nz (congrFun eq p))
  have size := (P.anchored_prefix_primitive_duality origin top tri start last).2.1
  rw [lineRank,size] at dimension
  exact ⟨equal,dimension⟩

end RKResearch.Certified.Graded.Chronological
