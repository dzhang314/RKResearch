module

public import RKCert.ReviewedNative.Chronological.AnchoredPhysicalBlock
public import RKCert.ReviewedNative.Chronological.PrefixProjectionDescent

public section

/-! # A selected late pivot compared to the literal retained block -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix

variable {K : Type*} [Field K] {n a b : ℕ}

/-- The literal earlier rows all survive deletion of a pivot in the
intervening block. -/
@[expose] def physicalLateHead (ab : a≤b) (a0 : 0<a)
    (p : PhysicalInterval n a b) :
    PhysicalPrefix n a ↪ {i : PhysicalPrefix n b // i≠physicalIntervalInclusion a0 p} :=
  ⟨fun i => ⟨physicalPrefixInclusion ab i,fun eq => by
      have h := congrArg (fun j : PhysicalPrefix n b => j.val.val) eq
      change i.val.val=p.val.val at h
      exact (Nat.not_lt.mpr p.property.1) (h ▸ i.property.2)⟩,
    fun _ _ eq => (physicalPrefixInclusion ab).injective (congrArg Subtype.val eq)⟩

/-- The retained interval indices embed by their real physical
coordinates into the kept whole prefix. -/
@[expose] def physicalLateBlock (a0 : 0<a) (p : PhysicalInterval n a b) :
    {i : PhysicalInterval n a b // i≠p} ↪
      {i : PhysicalPrefix n b // i≠physicalIntervalInclusion a0 p} :=
  ⟨fun i => ⟨physicalIntervalInclusion a0 i.val,
      fun eq => i.property ((physicalIntervalInclusion a0).injective eq)⟩,
    fun _ _ eq => Subtype.ext ((physicalIntervalInclusion a0).injective (congrArg Subtype.val eq))⟩

/-- Exact partition of the kept prefix into its original head and
its same-pivot retained block. -/
@[expose] noncomputable def physicalLateSplit (ab : a≤b) (a0 : 0<a) (p : PhysicalInterval n a b) :
    PhysicalPrefix n a ⊕ {i : PhysicalInterval n a b // i≠p} ≃
      {i : PhysicalPrefix n b // i≠physicalIntervalInclusion a0 p} :=
  Equiv.ofBijective (Sum.elim (physicalLateHead ab a0 p) (physicalLateBlock a0 p)) (by
    let E := physicalPrefixSplit (n := n) ab a0
    constructor
    · intro i j eq
      cases i with
      | inl i =>
        cases j with
        | inl j => exact congrArg Sum.inl ((physicalLateHead ab a0 p).injective eq)
        | inr j =>
          have h : E (Sum.inl i)=E (Sum.inr j.val) := congrArg Subtype.val eq
          cases (E.injective h)
      | inr i =>
        cases j with
        | inl j =>
          have h : E (Sum.inr i.val)=E (Sum.inl j) := congrArg Subtype.val eq
          cases (E.injective h)
        | inr j => exact congrArg Sum.inr ((physicalLateBlock a0 p).injective eq)
    · intro i
      obtain ⟨j,hj⟩ := E.surjective i.val
      cases j with
      | inl j => exact ⟨Sum.inl j,Subtype.ext hj⟩
      | inr j =>
        have off : j≠p := fun eq => i.property (hj.symm.trans (congrArg (physicalIntervalInclusion a0) eq))
        exact ⟨Sum.inr ⟨j,off⟩,Subtype.ext hj⟩)

@[simp] theorem physicalLateSplit_inl (ab : a≤b) (a0 : 0<a) (p : PhysicalInterval n a b)
    (i : PhysicalPrefix n a) :
    physicalLateSplit ab a0 p (.inl i)=physicalLateHead ab a0 p i := rfl

@[simp] theorem physicalLateSplit_inr (ab : a≤b) (a0 : 0<a) (p : PhysicalInterval n a b)
    (i : {i : PhysicalInterval n a b // i≠p}) :
    physicalLateSplit ab a0 p (.inr i)=physicalLateBlock a0 p i := rfl

/-- Comparison of the literal diagonal block of the projected
whole-prefix primitive with the independent same-pivot projection
of the original interval primitive. -/
theorem physicalLate_projected_primitive_block
    (ab : a≤b) (a0 : 0<a) (p : PhysicalInterval n a b)
    (M : Matrix (Fin n) (Fin n) K) (w : PhysicalPrefix n b → K) :
    let I := PhysicalPrefix n b
    let J := PhysicalInterval n a b
    let f := physicalIntervalInclusion (n := n) (c := b) a0
    let g := physicalLateBlock a0 p
    let π := deleteAlong w (f p)
    let πJ := deleteAlong (w ∘ f) p
    let ι := insertWithout (K := K) (f p)
    let ιJ := insertWithout (K := K) p
    let B : Matrix I I K := M.submatrix Subtype.val Subtype.val
    let L : Matrix J J K := M.submatrix Subtype.val Subtype.val
    let B' := (π.comp B.mulVecLin).comp ι
    let L' := (πJ.comp L.mulVecLin).comp ιJ
    ((LinearMap.funLeft K K g).comp B').comp (extendColumn g)=L' := by
  classical
  intro I J f g π πJ ι ιJ B L B' L'
  let h := physicalPrefixInclusion (n := n) ab
  let e := physicalLateHead ab a0 p
  have no (i : PhysicalPrefix n a) : ¬∃ j, f j=h i := by
    rintro ⟨j,eq⟩
    have q := congrArg (fun t : I => t.val.val) eq
    change j.val.val=i.val.val at q
    exact (Nat.not_lt.mpr j.property.1) (q ▸ i.property.2)
  have ins (v : {i : J // i≠p} → K) :
      ι (extendColumn g v)=extendColumn f (ιJ v) := by
    funext i
    obtain ⟨t,rfl⟩ := (physicalPrefixSplit ab a0).surjective i
    rcases t with t | t
    · change ι (extendColumn g v) (e t).val=extendColumn f (ιJ v) (h t)
      rw [insertWithout_kept]
      have off : ¬∃ j, g j=e t := fun ⟨j,eq⟩ => no t ⟨j.val,congrArg Subtype.val eq⟩
      change Function.extend g v 0 (e t)=Function.extend f (ιJ v) 0 (h t)
      rw [Function.extend_apply' _ _ _ off,Function.extend_apply' _ _ _ (no t),Pi.zero_apply,Pi.zero_apply]
    · by_cases tp : t=p
      · subst t
        change insertWithout (f p) (extendColumn g v) (f p)=Function.extend f (ιJ v) 0 (f p)
        rw [insertWithout_pivot,f.injective.extend_apply,insertWithout_pivot]
      · let k : {i : J // i≠p} := ⟨t,tp⟩
        change insertWithout (f p) (extendColumn g v) (g k).val=Function.extend f (ιJ v) 0 (f k.val)
        rw [insertWithout_kept,f.injective.extend_apply,insertWithout_kept]
        exact g.injective.extend_apply v 0 k
  have read (z : J → K) : (B.mulVecLin (extendColumn f z)) ∘ f=L.mulVecLin z := by
    have za : extendColumn f z ∘ h=0 := funext (fun i => by
      change Function.extend f z 0 (h i)=0
      rw [Function.extend_apply' _ _ _ (no i),Pi.zero_apply])
    have zj : extendColumn f z ∘ f=z := funext (fun i => f.injective.extend_apply z 0 i)
    have q := physicalPrefix_mulVec_split ab a0 B (extendColumn f z)
    change B.mulVecLin (extendColumn f z)=(B.submatrix id h).mulVecLin (extendColumn f z ∘ h)+
      (B.submatrix id f).mulVecLin (extendColumn f z ∘ f) at q
    rw [za,zj,map_zero,zero_add] at q
    funext j
    exact congrFun q (f j)
  apply LinearMap.ext
  intro v
  funext j
  change π (B.mulVecLin (ι (extendColumn g v))) (g j)=πJ (L.mulVecLin (ιJ v)) j
  rw [ins]
  change πJ (B.mulVecLin (extendColumn f (ιJ v)) ∘ f) j=_
  rw [read]

/-- The genuine late projected primitive has the unchanged earlier
diagonal read, zero upper-right block, and the same-pivot kept full
block as its lower-right read. These are simultaneous read
identities on the actual partition, not a new block basis. -/
theorem physicalLate_projected_primitive_parts
    (ab : a≤b) (a0 : 0<a) (p : PhysicalInterval n a b)
    (M : Matrix (Fin n) (Fin n) K) (tri : ∀ i j, i.val<j.val → M i j=0)
    (w : PhysicalPrefix n b → K)
    (head : ∀ i : PhysicalPrefix n a, w (physicalPrefixInclusion ab i)=0) :
    let I := PhysicalPrefix n b
    let J := PhysicalInterval n a b
    let f := physicalIntervalInclusion (n := n) (c := b) a0
    let j := physicalLateBlock a0 p
    let h := physicalLateHead ab a0 p
    let π := deleteAlong w (f p)
    let ι := insertWithout (K := K) (f p)
    let B : Matrix I I K := M.submatrix Subtype.val Subtype.val
    let B₁ : Matrix (PhysicalPrefix n a) (PhysicalPrefix n a) K :=
      M.submatrix Subtype.val Subtype.val
    let L : Matrix J J K := M.submatrix Subtype.val Subtype.val
    let B' := (π.comp B.mulVecLin).comp ι
    let L' := ((deleteAlong (w ∘ f) p).comp L.mulVecLin).comp (insertWithout p)
    let B₀' := ((LinearMap.funLeft K K j).comp B').comp (extendColumn h)
    (∀ v, (B' v) ∘ h=B₁.mulVecLin (v ∘ h)) ∧
    ∀ v, (B' v) ∘ j=B₀' (v ∘ h)+L' (v ∘ j) := by
  classical
  intro I J f j h π ι B B₁ L B' L' B₀'
  let g := physicalPrefixInclusion (n := n) ab
  have cross (i : PhysicalPrefix n a) (k : {i : J // i≠p}) : h i≠j k := by
    intro eq
    have z := congrArg (fun q : {i : I // i≠f p} => q.val.val.val) eq
    change i.val.val=k.val.val.val at z
    exact (Nat.not_lt.mpr k.val.property.1) (z ▸ i.property.2)
  constructor
  · intro v
    have read : ι v ∘ g=v ∘ h := funext (fun i => insertWithout_kept (f p) v (h i))
    have before := physicalPrefix_mulVec_head ab a0 B (fun i j lt => tri i.val j.val lt) (ι v)
    rw [read] at before
    funext i
    change deleteAlong w (f p) (B.mulVecLin (ι v)) (h i)=_
    rw [deleteAlong_apply]
    change (B.mulVecLin (ι v)) (g i)-(B.mulVecLin (ι v)) (f p)*(w (g i)/w (f p))=_
    rw [head,zero_div,mul_zero,sub_zero]
    exact congrFun before i
  · intro v
    have split : extendColumn h (v ∘ h)+extendColumn j (v ∘ j)=v := by
      funext i
      obtain ⟨k,rfl⟩ := (physicalLateSplit ab a0 p).surjective i
      rcases k with k | k
      · rw [physicalLateSplit_inl]
        change Function.extend h (v ∘ h) 0 (h k)+Function.extend j (v ∘ j) 0 (h k)=v (h k)
        have off : ¬∃ l, j l=h k := fun ⟨l,z⟩ => cross k l z.symm
        rw [h.injective.extend_apply,Function.extend_apply' _ _ _ off,Pi.zero_apply,add_zero]
        rfl
      · rw [physicalLateSplit_inr]
        change Function.extend h (v ∘ h) 0 (j k)+Function.extend j (v ∘ j) 0 (j k)=v (j k)
        have off : ¬∃ l, h l=j k := fun ⟨l,z⟩ => cross l k z
        rw [j.injective.extend_apply,Function.extend_apply' _ _ _ off,Pi.zero_apply,zero_add]
        rfl
    have lb := physicalLate_projected_primitive_block ab a0 p M w
    have rb := LinearMap.congr_fun lb (v ∘ j)
    change B' (extendColumn j (v ∘ j)) ∘ j=L' (v ∘ j) at rb
    calc
      _ = B' (extendColumn h (v ∘ h)+extendColumn j (v ∘ j)) ∘ j :=
        congrArg (fun u => B' u ∘ j) split.symm
      _ = _ := by
        rw [map_add]
        change B₀' (v ∘ h)+B' (extendColumn j (v ∘ j)) ∘ j=_
        rw [rb]

end RKResearch.Certified.Graded.Chronological
