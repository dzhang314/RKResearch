module

public import RKCert.ReviewedNative.Chronological.AnchoredPrecedingFull
public import RKCert.ReviewedNative.Chronological.AnchoredPhysicalBlock
public import RKCert.ReviewedNative.Chronological.AnchoredPrefixPrimitiveDuality
import Lean.Elab.Tactic.Omega

public section

/-! # The live earlier read of the full preceding primitive kernel -/

namespace RKResearch.Certified.Graded.Chronological

open Module Matrix Reverse

variable {K : Type*} [Field K]

/-- In the equal-error full-rank allocation, the whole preceding
prefix primitive kernel has exactly the invisible error line left
on the earlier prefix. The other g−1 directions are supported on
the literal full block. -/
theorem ResidualBand.first_deficient_preceding_primitive_head_line
    {d g : ℕ} (P : ResidualBand K d g)
    (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 3≤g) (near : 2*g*g+5*g≤d+1)
    (a b : ℕ) (ab : a≤b)
    (w : Fin (d+1) → K) (hw : w∈P.W) :
    let T := P.bandTransport.vecMulLinear
    let C := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T (C ⊓ annih P.W)
    a=e (g-2)+1 →
    b=e (g-1) →
    rowIngress T 0 (e (g-1)+1) (e g)<g →
    finrank K (prefixErrors P.W a)=g →
    finrank K (prefixErrors P.W b)=g →
    w∈annih (rowGraph T 0 b) →
    let A := PhysicalPrefix (d+1) a
    let wA : A → K := fun i => w i.val
    wA≠0 →
    let R := physicalPrefixRestriction (K := K) (n := d+1) ab
    let D := prefixPrimitive P.primitiveMatrix P.W b
    D.ker.map R=K ∙ wA := by
  classical
  intro T C e ha hb short rankA rankB invisible A wA live R D
  have a0 : 0<a := by rw [ha]; exact Nat.succ_pos _
  have last : b≤d+1 := hb ▸ rowEnd_le _
  let I := PhysicalPrefix (d+1) b
  let J := PhysicalInterval (d+1) a b
  let f := physicalIntervalInclusion (n := d+1) (c := b) a0
  let h := physicalPrefixInclusion (n := d+1) ab
  let M := P.primitiveMatrix
  let B : Matrix J J K := M.submatrix Subtype.val Subtype.val
  let L : Matrix I I K := M.submatrix Subtype.val Subtype.val
  let E := extendColumn (K := K) f
  let K₀ := D.ker
  obtain ⟨_,dimBlock,_⟩ :=
    P.first_deficient_preceding_full_of_equal_errors origin top tri large near a b ha hb short
      (rankA.trans rankB.symm)
  change finrank K B.mulVecLin.ker=g-1 at dimBlock
  have injE : Function.Injective E := by
    intro u v eq
    funext j
    have q := congrFun eq (f j)
    change Function.extend f u 0 (f j)=Function.extend f v 0 (f j) at q
    rwa [f.injective.extend_apply,f.injective.extend_apply] at q
  have im (z : J → K) (hz : z∈B.mulVecLin.ker) : E z∈K₀ ⊓ R.ker := by
    have head : E z ∘ h=0 := by
      funext i
      have away : ¬∃ j, f j=h i := by
        rintro ⟨j,hit⟩
        have q := congrArg (fun p : I => p.val.val) hit
        change j.val.val=i.val.val at q
        exact (Nat.not_lt.mpr j.property.1) (q ▸ i.property.2)
      change Function.extend f z 0 (h i)=0
      rw [Function.extend_apply' _ _ _ away,Pi.zero_apply]
    have late : E z ∘ f=z := funext (fun j => f.injective.extend_apply z 0 j)
    have all : L.mulVecLin (E z)=0 := by
      have eq := physicalPrefix_mulVec_split ab a0 L (E z)
      change L.mulVecLin (E z)=
        (L.submatrix id h).mulVecLin (E z ∘ h)+(L.submatrix id f).mulVecLin (E z ∘ f) at eq
      rw [head,late,map_zero,zero_add] at eq
      rw [eq]
      funext i
      by_cases hi : i.val.val<a
      · change (∑ j : J, M i.val j.val*z j)=0
        exact Finset.sum_eq_zero (fun j _ => by
          change P.B i.val j.val*z j=0
          rw [tri _ _ (hi.trans_le j.property.1),zero_mul])
      · let j : J := ⟨i.val,Nat.le_of_not_gt hi,i.property.2⟩
        exact congrFun (LinearMap.mem_ker.mp hz) j
    refine ⟨LinearMap.mem_ker.mpr ?_, LinearMap.mem_ker.mpr head⟩
    change (prefixErrors P.W b).mkQ (L.mulVecLin (E z))=0
    rw [all,map_zero]
  have low : g-1≤finrank K (K₀ ⊓ R.ker : Submodule K (I → K)) := by
    have incl : B.mulVecLin.ker.map E≤K₀ ⊓ R.ker := by
      rintro _ ⟨z,hz,rfl⟩
      exact im z hz
    have eInj : Function.Injective (E.domRestrict B.mulVecLin.ker) :=
      fun u v eq => Subtype.ext (injE eq)
    have d := LinearMap.finrank_range_of_inj eInj
    rw [LinearMap.range_domRestrict,dimBlock] at d
    rw [← d]
    exact Submodule.finrank_mono incl
  have dim := (R.domRestrict K₀).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,
    (K₀.equivSubtypeMap (R.ker.comap K₀.subtype)).finrank_eq,Submodule.map_comap_subtype] at dim
  have dk : finrank K K₀=g :=
    (P.anchored_prefix_primitive_duality origin top tri (a0.trans_le ab) last).2.1.trans rankB
  rw [dk] at dim
  have sum : finrank K (K₀.map R)+(g-1)≤g :=
    (Nat.add_le_add_left low _).trans_eq dim
  have bound : finrank K (K₀.map R)+(g-1)≤1+(g-1) := by
    rw [Nat.add_comm 1 (g-1),Nat.sub_add_cancel (by omega : 1≤g)]
    exact sum
  have cap : finrank K (K₀.map R)≤1 := Nat.le_of_add_le_add_right bound
  have wD : (fun i : I => w i.val)∈K₀ :=
    P.anchored_prefix_primitive_of_invisible origin top tri (a0.trans_le ab) last w hw invisible
  have contain : K ∙ wA≤K₀.map R := by
    apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    exact ⟨_,wD,rfl⟩
  exact (Submodule.eq_of_le_of_finrank_le contain (cap.trans (finrank_span_singleton live).ge)).symm

end RKResearch.Certified.Graded.Chronological
