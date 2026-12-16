module

public import RKCert.ReviewedNative.Chronological.AnchoredPrecedingQuotient
public import RKCert.ReviewedNative.Chronological.LiteralPivotQuotient
public import RKCert.ReviewedNative.Chronological.PhysicalLatePivotCoordinates

public section

/-! # Actual late-pivot block arrows in the literal kept coordinates -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Module Reverse

/-- The literal late pivot realizes the locally shortened
block in kept coordinates, with no reference to a terminal cut. -/
theorem ResidualBand.late_pivot_kept_block_of_shortening
    {K : Type*} [Field K] {d g a b : ℕ}
    (P : ResidualBand K d g) (origin : ∀ w∈P.W, w 0=0)
    (ab : a≤b) (a0 : 0<a)
    (w : Fin (d+1) → K) (hw : w∈P.W) (p : PhysicalPrefix (d+1) b) :
    (∀ i : PhysicalPrefix (d+1) a, w i.val=0) →
    w p.val≠0 →
    let I := PhysicalPrefix (d+1) b
    let J := PhysicalInterval (d+1) a b
    let f := physicalIntervalInclusion (n := d+1) (c := b) a0
    let wB : I → K := fun i => w i.val
    let wJ : J → K := wB ∘ f
    let π := deleteAlong wB p
    let B : Matrix I I K := P.primitiveMatrix.submatrix Subtype.val Subtype.val
    let L : Matrix J J K := P.primitiveMatrix.submatrix Subtype.val Subtype.val
    ((∀ i : Fin (d+1), i.val<a → w i=0) →
      let X := LinearMap.mulLeft K (fun j : J => P.x j.val)
      let D := L.vecMulLinear
      let H := annih (K ∙ wJ)
      wJ≠0 → H≤H.comap X ∧ H.map D=H ⊓ D.ker ∧
        finrank K (H ⊓ D.ker : Submodule K (J → K))=g-1 ∧
        finrank K H=2*(g-1) ∧ H≤(D.comp X-X.comp D).ker) →
    ∃ pJ : J, f pJ=p ∧
      let q := physicalLateBlock a0 pJ
      let Bq := ((deleteAlong wB (f pJ)).comp B.mulVecLin).comp (insertWithout (f pJ))
      let L' := ((deleteAlong wJ pJ).comp L.mulVecLin).comp (insertWithout pJ)
      let X' := LinearMap.mulLeft K (fun j : {i : J // i≠pJ} => P.x j.val.val)
      (((LinearMap.funLeft K K q).comp Bq).comp (extendColumn q)=L') ∧
      L'.ker=LinearMap.range L' ∧ finrank K L'.ker=g-1 ∧
      (∀ z, L' (X' z)=X' (L' z)) ∧
      π (fun i : I => P.x i.val*w i.val)=0 := by
  classical
  intro head hp I J f wB wJ π B L shorten
  have pLate : a≤p.val.val := by
    by_contra! early
    exact hp (head ⟨p.val,p.property.1,early⟩)
  let pJ : J := ⟨p.val,pLate,p.property.2⟩
  have pEq : f pJ=p := Subtype.ext rfl
  have fullHead (i : Fin (d+1)) (hi : i.val<a) : w i=0 := by
    by_cases h : i=0
    · rw [h,origin w hw]
    · exact head ⟨i,Nat.pos_of_ne_zero (fun e => h (Fin.ext e)),hi⟩
  have hpJ : wJ pJ≠0 := hp
  have live : wJ≠0 := fun z => hpJ (congrFun z pJ)
  obtain ⟨clock,full,size,dim,comm⟩ := shorten fullHead live
  let xJ : J → K := fun j => P.x j.val
  let V := K ∙ wJ
  obtain ⟨Dq,Xq,dLaw,xLaw,kernel,rank,commute⟩ :=
    quotient_columns_of_annihilator_full L xJ V (g-1) clock full size dim comm
  obtain ⟨k,r,c⟩ :=
    deleteAlong_full_quotient_arrows wJ xJ pJ hpJ L.mulVecLin (g-1) Dq Xq dLaw xLaw kernel rank commute
  have xMem : xJ*wJ∈V := by
    have wMem : wJ∈V := Submodule.mem_span_singleton_self wJ
    have zero : V.mkQ wJ=0 := (Submodule.Quotient.mk_eq_zero _).mpr wMem
    have eq := xLaw wJ
    change Xq (V.mkQ wJ)=V.mkQ (xJ*wJ) at eq
    rw [zero,map_zero] at eq
    exact (Submodule.Quotient.mk_eq_zero _).mp eq.symm
  obtain ⟨s,xEq⟩ := Submodule.mem_span_singleton.mp xMem
  have wxB : (fun i : I => P.x i.val*w i.val)=s • wB := by
    funext i
    by_cases hi : i.val.val<a
    · change P.x i.val*w i.val=s*w i.val
      rw [fullHead _ hi,mul_zero,mul_zero]
    · let j : J := ⟨i.val,Nat.le_of_not_gt hi,i.property.2⟩
      exact (congrFun xEq j).symm
  have zeroPi : π wB=0 := by
    have wk : wB∈π.ker := (deleteAlong_split wB p hp).2.1.symm ▸
      (Submodule.mem_span_singleton_self wB : wB∈K ∙ wB)
    exact LinearMap.mem_ker.mp wk
  refine ⟨pJ,pEq,physicalLate_projected_primitive_block ab a0 pJ P.primitiveMatrix wB,k,r,c,?_⟩
  rw [wxB,map_smul,zeroPi,smul_zero]

/-- In the one-extra-error allocation, the exact selected late
pivot is on the literal preceding interval. In that same
kept-coordinate chart the diagonal block of the projected whole
prefix is full, clock-commuting, with primitive nullity g−1.
The clock-multiplied invisible error is already killed by the
literal deletion, even before quotienting the retained errors. -/
theorem ResidualBand.first_deficient_late_pivot_kept_block_at_terminal_cut
    {K : Type*} [Field K] {d g : ℕ}
    (P : ResidualBand K d g) (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 2≤g)
    (a b : ℕ) (ab : a≤b) (a0 : 0<a)
    (w : Fin (d+1) → K) (hw : w∈P.W) (p : PhysicalPrefix (d+1) b) :
    let T := P.bandTransport.vecMulLinear
    let C := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T (C ⊓ annih P.W)
    a=e (g-2)+1 →
    b=e (g-1) →
    rowIngress T 0 (e (g-1)+1) (e g)<g → e (g+1)=g*g+5*g →
    finrank K (prefixErrors P.W a)<finrank K (prefixErrors P.W b) →
    w∈annih (rowGraph T 0 b) →
    (∀ i : PhysicalPrefix (d+1) a, w i.val=0) →
    w p.val≠0 →
    let I := PhysicalPrefix (d+1) b
    let J := PhysicalInterval (d+1) a b
    let f := physicalIntervalInclusion (n := d+1) (c := b) a0
    let wB : I → K := fun i => w i.val
    let wJ : J → K := wB ∘ f
    let π := deleteAlong wB p
    let B : Matrix I I K := P.primitiveMatrix.submatrix Subtype.val Subtype.val
    let L : Matrix J J K := P.primitiveMatrix.submatrix Subtype.val Subtype.val
    ∃ pJ : J, f pJ=p ∧
      let q := physicalLateBlock a0 pJ
      let Bq := ((deleteAlong wB (f pJ)).comp B.mulVecLin).comp (insertWithout (f pJ))
      let L' := ((deleteAlong wJ pJ).comp L.mulVecLin).comp (insertWithout pJ)
      let X' := LinearMap.mulLeft K (fun j : {i : J // i≠pJ} => P.x j.val.val)
      (((LinearMap.funLeft K K q).comp Bq).comp (extendColumn q)=L') ∧
      L'.ker=LinearMap.range L' ∧ finrank K L'.ker=g-1 ∧
      (∀ z, L' (X' z)=X' (L' z)) ∧
      π (fun i : I => P.x i.val*w i.val)=0 := by
  intro T C e ha hb short cut more invisible head hp
  exact P.late_pivot_kept_block_of_shortening origin ab a0 w hw p head hp
    (P.first_deficient_preceding_shortening_rows_at_terminal_cut origin top tri large a b w
      ha hb short cut more hw invisible)

/-- In the one-extra-error allocation, the exact selected late
pivot is on the literal preceding interval. In that same
kept-coordinate chart the diagonal block of the projected whole
prefix is full, clock-commuting, with primitive nullity g−1.
The clock-multiplied invisible error is already killed by the
literal deletion, even before quotienting the retained errors. -/
theorem ResidualBand.first_deficient_late_pivot_kept_block_of_two
    {K : Type*} [Field K] {d g : ℕ}
    (P : ResidualBand K d g) (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 2≤g) (near : 2*g*g+5*g≤d+1)
    (a b : ℕ) (ab : a≤b) (a0 : 0<a)
    (w : Fin (d+1) → K) (hw : w∈P.W) (p : PhysicalPrefix (d+1) b) :
    let T := P.bandTransport.vecMulLinear
    let C := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T (C ⊓ annih P.W)
    a=e (g-2)+1 →
    b=e (g-1) →
    rowIngress T 0 (e (g-1)+1) (e g)<g →
    finrank K (prefixErrors P.W a)<finrank K (prefixErrors P.W b) →
    w∈annih (rowGraph T 0 b) →
    (∀ i : PhysicalPrefix (d+1) a, w i.val=0) →
    w p.val≠0 →
    let I := PhysicalPrefix (d+1) b
    let J := PhysicalInterval (d+1) a b
    let f := physicalIntervalInclusion (n := d+1) (c := b) a0
    let wB : I → K := fun i => w i.val
    let wJ : J → K := wB ∘ f
    let π := deleteAlong wB p
    let B : Matrix I I K := P.primitiveMatrix.submatrix Subtype.val Subtype.val
    let L : Matrix J J K := P.primitiveMatrix.submatrix Subtype.val Subtype.val
    ∃ pJ : J, f pJ=p ∧
      let q := physicalLateBlock a0 pJ
      let Bq := ((deleteAlong wB (f pJ)).comp B.mulVecLin).comp (insertWithout (f pJ))
      let L' := ((deleteAlong wJ pJ).comp L.mulVecLin).comp (insertWithout pJ)
      let X' := LinearMap.mulLeft K (fun j : {i : J // i≠pJ} => P.x j.val.val)
      (((LinearMap.funLeft K K q).comp Bq).comp (extendColumn q)=L') ∧
      L'.ker=LinearMap.range L' ∧ finrank K L'.ker=g-1 ∧
      (∀ z, L' (X' z)=X' (L' z)) ∧
      π (fun i : I => P.x i.val*w i.val)=0 := by
  intro T C e ha hb short
  have cut := (P.first_deficient_block tri origin top large near short).2.2.1
  exact P.first_deficient_late_pivot_kept_block_at_terminal_cut origin top tri large a b ab a0 w hw p ha hb short cut

theorem ResidualBand.first_deficient_late_pivot_kept_block
    {K : Type*} [Field K] {d g : ℕ}
    (P : ResidualBand K d g) (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 3≤g) (near : 2*g*g+5*g≤d+1)
    (a b : ℕ) (ab : a≤b) (a0 : 0<a)
    (w : Fin (d+1) → K) (hw : w∈P.W) (p : PhysicalPrefix (d+1) b) :
    let T := P.bandTransport.vecMulLinear
    let C := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T (C ⊓ annih P.W)
    a=e (g-2)+1 →
    b=e (g-1) →
    rowIngress T 0 (e (g-1)+1) (e g)<g →
    finrank K (prefixErrors P.W a)<finrank K (prefixErrors P.W b) →
    w∈annih (rowGraph T 0 b) →
    (∀ i : PhysicalPrefix (d+1) a, w i.val=0) →
    w p.val≠0 →
    let I := PhysicalPrefix (d+1) b
    let J := PhysicalInterval (d+1) a b
    let f := physicalIntervalInclusion (n := d+1) (c := b) a0
    let wB : I → K := fun i => w i.val
    let wJ : J → K := wB ∘ f
    let π := deleteAlong wB p
    let B : Matrix I I K := P.primitiveMatrix.submatrix Subtype.val Subtype.val
    let L : Matrix J J K := P.primitiveMatrix.submatrix Subtype.val Subtype.val
    ∃ pJ : J, f pJ=p ∧
      let q := physicalLateBlock a0 pJ
      let Bq := ((deleteAlong wB (f pJ)).comp B.mulVecLin).comp (insertWithout (f pJ))
      let L' := ((deleteAlong wJ pJ).comp L.mulVecLin).comp (insertWithout pJ)
      let X' := LinearMap.mulLeft K (fun j : {i : J // i≠pJ} => P.x j.val.val)
      (((LinearMap.funLeft K K q).comp Bq).comp (extendColumn q)=L') ∧
      L'.ker=LinearMap.range L' ∧ finrank K L'.ker=g-1 ∧
      (∀ z, L' (X' z)=X' (L' z)) ∧
      π (fun i : I => P.x i.val*w i.val)=0 := by
  exact P.first_deficient_late_pivot_kept_block_of_two origin top tri (by omega : 2≤g) near a b ab a0 w hw p

end RKResearch.Certified.Graded.Chronological
