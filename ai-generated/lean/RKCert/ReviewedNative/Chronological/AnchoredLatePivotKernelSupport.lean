module

public import RKCert.ReviewedNative.Chronological.AnchoredLatePivotKeptBlock
public import RKCert.ReviewedNative.Chronological.AnchoredProjectedPrimitiveKernel

public section

/-! # Exact late-pivot support and error visibility on the kept prefix -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Module Reverse

/-- Given the literal full kept primitive block, the projected
kernel and retained errors use the unchanged earlier head. -/
theorem ResidualBand.late_pivot_kernel_supported_of_kept_block
    {K : Type*} [Field K] {d g a b : ℕ}
    (P : ResidualBand K d g) (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 2≤g) (ab : a≤b) (a0 : 0<a) (bl : b≤d+1)
    (w : Fin (d+1) → K) (hw : w∈P.W) (p : PhysicalInterval (d+1) a b) :
    let T := P.bandTransport.vecMulLinear
    finrank K (prefixErrors P.W a)=g-1 →
    finrank K (prefixErrors P.W b)=g →
    w∈annih (rowGraph T 0 b) →
    (∀ i : PhysicalPrefix (d+1) a, w i.val=0) →
    w p.val≠0 →
    let I := PhysicalPrefix (d+1) b
    let f := physicalIntervalInclusion (n := d+1) (c := b) a0
    let u : I → K := fun i => w i.val
    let π := deleteAlong u (f p)
    let ι := insertWithout (K := K) (f p)
    let W := prefixErrors P.W b
    let W' := W.map π
    let B : Matrix I I K := P.primitiveMatrix.submatrix Subtype.val Subtype.val
    let B' := (π.comp B.mulVecLin).comp ι
    let D' := W'.mkQ.comp B'
    let R := LinearMap.funLeft K K (physicalLateHead ab a0 p)
    let J := PhysicalInterval (d+1) a b
    let F := physicalLateBlock a0 p
    let L : Matrix J J K := P.primitiveMatrix.submatrix Subtype.val Subtype.val
    let L' := ((deleteAlong (u ∘ f) p).comp L.mulVecLin).comp (insertWithout p)
    ((LinearMap.funLeft K K F).comp B').comp (extendColumn F)=L' →
    finrank K L'.ker=g-1 →
    D'.ker≤R.ker ∧ W'.map R=prefixErrors P.W a ∧ Disjoint W' R.ker := by
  classical
  intro T rankA rankB invis head hp I f u π ι W W' B B' D' R J F L L' block dimL
  let I' := {i : I // i≠f p}
  let J' := {i : J // i≠p}
  let h := physicalPrefixInclusion (n := d+1) ab
  let H := physicalLateHead ab a0 p
  let E := extendColumn (K := K) F
  have dimK := (P.anchored_projected_primitive_kernel origin top tri (a0.trans_le ab) bl w hw (f p)
    invis hp).2
  change finrank K D'.ker+1=finrank K W at dimK
  rw [rankB] at dimK
  have dk : finrank K D'.ker=g-1 := by omega
  have rawHead (v : I → K) (i : PhysicalPrefix (d+1) a) : π v (H i)=v (h i) := by
    change deleteAlong u (f p) v (H i)=v (h i)
    rw [deleteAlong_apply]
    change v (h i)-v (f p)*(w i.val/u (f p))=v (h i)
    rw [head,zero_div,mul_zero,sub_zero]
  have no (i : PhysicalPrefix (d+1) a) : ¬∃ j, F j=H i := by
    rintro ⟨j,eq⟩
    have h' := congrArg (fun t : I' => t.val.val.val) eq
    change j.val.val.val=i.val.val at h'
    exact (Nat.not_lt.mpr j.val.property.1) (h' ▸ i.property.2)
  have supHead (v : J' → K) : ι (E v) ∘ h=0 := by
    funext i
    change insertWithout (f p) (E v) (H i).val=0
    rw [insertWithout_kept]
    change Function.extend F v 0 (H i)=0
    rw [Function.extend_apply' _ _ _ (no i),Pi.zero_apply]
  have supported (v : J' → K) (hv : v∈L'.ker) : E v∈D'.ker ⊓ R.ker := by
    have readB : B' (E v)=0 := by
      funext i
      obtain ⟨t,rfl⟩ := (physicalLateSplit ab a0 p).surjective i
      rcases t with t | t
      · rw [physicalLateSplit_inl]
        change π (B.mulVecLin (ι (E v))) (H t)=0
        rw [rawHead]
        have eq := physicalPrefix_mulVec_head ab a0 B
          (fun i j lt => tri i.val j.val lt) (ι (E v))
        rw [supHead,Matrix.mulVec_zero] at eq
        exact congrFun eq t
      · rw [physicalLateSplit_inr]
        change ((LinearMap.funLeft K K F).comp B').comp E v t=0
        rw [block]
        exact congrFun (LinearMap.mem_ker.mp hv) t
    refine ⟨LinearMap.mem_ker.mpr ?_,LinearMap.mem_ker.mpr ?_⟩
    · change W'.mkQ (B' (E v))=0
      rw [readB,map_zero]
    · funext t
      change Function.extend F v 0 (H t)=0
      rw [Function.extend_apply' _ _ _ (no t),Pi.zero_apply]
  have extendInj : Function.Injective (E.domRestrict L'.ker) := by
    intro u v eq
    apply Subtype.ext
    funext i
    have q := congrFun eq (F i)
    change Function.extend F u.val 0 (F i)=Function.extend F v.val 0 (F i) at q
    rwa [F.injective.extend_apply,F.injective.extend_apply] at q
  have erank := LinearMap.finrank_range_of_inj extendInj
  rw [LinearMap.range_domRestrict,dimL] at erank
  have incl : L'.ker.map E≤D'.ker ⊓ R.ker := by
    rintro _ ⟨v,hv,rfl⟩
    exact supported v hv
  have bound : finrank K D'.ker≤finrank K (D'.ker ⊓ R.ker : Submodule K (I' → K)) := by
    rw [dk,← erank]
    exact Submodule.finrank_mono incl
  have eqK : D'.ker ⊓ R.ker=D'.ker := Submodule.eq_of_le_of_finrank_le inf_le_left bound
  have support : D'.ker≤R.ker := eqK ▸ inf_le_right
  have eqW : W'.map R=prefixErrors P.W a := by
    apply le_antisymm
    · rintro _ ⟨_,⟨_,⟨z,hz,rfl⟩,rfl⟩,rfl⟩
      refine ⟨z,hz,?_⟩
      funext i
      exact (rawHead (fun k : I => z k.val) i).symm
    · rintro _ ⟨z,hz,rfl⟩
      let v : I → K := fun i => z i.val
      refine ⟨π v,⟨v,⟨z,hz,rfl⟩,rfl⟩,?_⟩
      funext i
      exact rawHead v i
  have lost : π.ker=K ∙ u := (deleteAlong_split u (f p) hp).2.1
  have lostW : π.ker≤W := by
    rw [lost,Submodule.span_singleton_le_iff_mem]
    exact ⟨w,hw,rfl⟩
  have lostDim : finrank K π.ker=1 := by
    rw [lost]
    exact finrank_span_singleton (fun eq => hp (congrFun eq (f p)))
  have dimW := (π.domRestrict W).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,
    (W.equivSubtypeMap (π.ker.comap W.subtype)).finrank_eq,Submodule.map_comap_subtype,
    inf_eq_right.mpr lostW,lostDim,rankB] at dimW
  have eqDim : finrank K W'=g-1 :=
    Nat.add_right_cancel (dimW.trans (Nat.sub_add_cancel (by omega : 1≤g)).symm)
  have dimR := (R.domRestrict W').finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,eqW,rankA,eqDim] at dimR
  have r0 : finrank K (R.domRestrict W').ker=0 :=
    Nat.add_left_cancel (dimR.trans (Nat.add_zero (g-1)).symm)
  refine ⟨support,eqW,Submodule.disjoint_def.mpr ?_⟩
  intro v hv hr
  have v0 : (⟨v,hv⟩ : W')∈(R.domRestrict W').ker := LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hr)
  rw [Submodule.finrank_eq_zero.mp r0] at v0
  exact congrArg Subtype.val ((Submodule.mem_bot _).mp v0)

/-- After deletion of the actual late pivot, the whole primitive
kernel is supported on the kept block and the retained errors
are detected by the unchanged earlier head. This uses the same
selected literal late pivot in both the block and the prefix. -/
theorem ResidualBand.first_deficient_late_pivot_kernel_supported_at_terminal_cut
    {K : Type*} [Field K] {d g : ℕ}
    (P : ResidualBand K d g) (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 2≤g)
    (a b : ℕ) (ab : a≤b) (a0 : 0<a)
    (w : Fin (d+1) → K) (hw : w∈P.W) (p : PhysicalInterval (d+1) a b) :
    let T := P.bandTransport.vecMulLinear
    let C := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T (C ⊓ annih P.W)
    a=e (g-2)+1 →
    b=e (g-1) →
    rowIngress T 0 (e (g-1)+1) (e g)<g → e (g+1)=g*g+5*g →
    finrank K (prefixErrors P.W a)=g-1 →
    finrank K (prefixErrors P.W b)=g →
    w∈annih (rowGraph T 0 b) →
    (∀ i : PhysicalPrefix (d+1) a, w i.val=0) →
    w p.val≠0 →
    let I := PhysicalPrefix (d+1) b
    let f := physicalIntervalInclusion (n := d+1) (c := b) a0
    let u : I → K := fun i => w i.val
    let π := deleteAlong u (f p)
    let ι := insertWithout (K := K) (f p)
    let W := prefixErrors P.W b
    let W' := W.map π
    let B : Matrix I I K := P.primitiveMatrix.submatrix Subtype.val Subtype.val
    let B' := (π.comp B.mulVecLin).comp ι
    let D' := W'.mkQ.comp B'
    let R := LinearMap.funLeft K K (physicalLateHead ab a0 p)
    D'.ker≤R.ker ∧ W'.map R=prefixErrors P.W a ∧ Disjoint W' R.ker := by
  classical
  intro T C e ha hb short cut rankA rankB invis head hp
  let f := physicalIntervalInclusion (n := d+1) (c := b) a0
  have bl : b≤d+1 := hb ▸ rowEnd_le _
  have more : finrank K (prefixErrors P.W a)<finrank K (prefixErrors P.W b) := by
    rw [rankA,rankB]
    omega
  obtain ⟨q,qp,block,_,dimL,_,_⟩ :=
    P.first_deficient_late_pivot_kept_block_at_terminal_cut origin top tri large a b ab a0 w hw (f p)
      ha hb short cut more invis head hp
  have same : q=p := f.injective qp
  subst q
  exact P.late_pivot_kernel_supported_of_kept_block origin top tri large ab a0 bl w hw p
    rankA rankB invis head hp block dimL

/-- After deletion of the actual late pivot, the whole primitive
kernel is supported on the kept block and the retained errors
are detected by the unchanged earlier head. This uses the same
selected literal late pivot in both the block and the prefix. -/
theorem ResidualBand.first_deficient_late_pivot_kernel_supported_of_two
    {K : Type*} [Field K] {d g : ℕ}
    (P : ResidualBand K d g) (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 2≤g) (near : 2*g*g+5*g≤d+1)
    (a b : ℕ) (ab : a≤b) (a0 : 0<a)
    (w : Fin (d+1) → K) (hw : w∈P.W) (p : PhysicalInterval (d+1) a b) :
    let T := P.bandTransport.vecMulLinear
    let C := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T (C ⊓ annih P.W)
    a=e (g-2)+1 →
    b=e (g-1) →
    rowIngress T 0 (e (g-1)+1) (e g)<g →
    finrank K (prefixErrors P.W a)=g-1 →
    finrank K (prefixErrors P.W b)=g →
    w∈annih (rowGraph T 0 b) →
    (∀ i : PhysicalPrefix (d+1) a, w i.val=0) →
    w p.val≠0 →
    let I := PhysicalPrefix (d+1) b
    let f := physicalIntervalInclusion (n := d+1) (c := b) a0
    let u : I → K := fun i => w i.val
    let π := deleteAlong u (f p)
    let ι := insertWithout (K := K) (f p)
    let W := prefixErrors P.W b
    let W' := W.map π
    let B : Matrix I I K := P.primitiveMatrix.submatrix Subtype.val Subtype.val
    let B' := (π.comp B.mulVecLin).comp ι
    let D' := W'.mkQ.comp B'
    let R := LinearMap.funLeft K K (physicalLateHead ab a0 p)
    D'.ker≤R.ker ∧ W'.map R=prefixErrors P.W a ∧ Disjoint W' R.ker := by
  intro T C e ha hb short
  have cut := (P.first_deficient_block tri origin top large near short).2.2.1
  exact P.first_deficient_late_pivot_kernel_supported_at_terminal_cut origin top tri large a b ab a0 w hw p ha hb short cut

theorem ResidualBand.first_deficient_late_pivot_kernel_supported
    {K : Type*} [Field K] {d g : ℕ}
    (P : ResidualBand K d g) (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 3≤g) (near : 2*g*g+5*g≤d+1)
    (a b : ℕ) (ab : a≤b) (a0 : 0<a)
    (w : Fin (d+1) → K) (hw : w∈P.W) (p : PhysicalInterval (d+1) a b) :
    let T := P.bandTransport.vecMulLinear
    let C := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T (C ⊓ annih P.W)
    a=e (g-2)+1 →
    b=e (g-1) →
    rowIngress T 0 (e (g-1)+1) (e g)<g →
    finrank K (prefixErrors P.W a)=g-1 →
    finrank K (prefixErrors P.W b)=g →
    w∈annih (rowGraph T 0 b) →
    (∀ i : PhysicalPrefix (d+1) a, w i.val=0) →
    w p.val≠0 →
    let I := PhysicalPrefix (d+1) b
    let f := physicalIntervalInclusion (n := d+1) (c := b) a0
    let u : I → K := fun i => w i.val
    let π := deleteAlong u (f p)
    let ι := insertWithout (K := K) (f p)
    let W := prefixErrors P.W b
    let W' := W.map π
    let B : Matrix I I K := P.primitiveMatrix.submatrix Subtype.val Subtype.val
    let B' := (π.comp B.mulVecLin).comp ι
    let D' := W'.mkQ.comp B'
    let R := LinearMap.funLeft K K (physicalLateHead ab a0 p)
    D'.ker≤R.ker ∧ W'.map R=prefixErrors P.W a ∧ Disjoint W' R.ker := by
  exact P.first_deficient_late_pivot_kernel_supported_of_two origin top tri (by omega : 2≤g) near a b ab a0 w hw p

end RKResearch.Certified.Graded.Chronological
