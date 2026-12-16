module

public import RKCert.ReviewedNative.Chronological.AnchoredPrefixProjection
public import RKCert.ReviewedNative.Chronological.AnchoredPrecedingInvisibleLine
public import RKCert.ReviewedNative.Chronological.AnchoredPrefixRestriction
import Lean.Elab.Tactic.Omega

public section

/-! # A common physical projection on the two preceding prefixes -/

namespace RKResearch.Certified.Graded.Chronological

open Module Matrix Reverse

variable {K : Type*} [Field K] {d g : ℕ}

private theorem visibleFull_inj (P : ResidualBand K d g) (j : ℕ)
    (rankW : finrank K P.W=g) (rankj : finrank K (prefixErrors P.W j)=g) :
    Function.Injective
      ((LinearMap.funLeft K K (Subtype.val : PhysicalPrefix (d+1) j → Fin (d+1))).domRestrict P.W) := by
  let ρ := LinearMap.funLeft K K (Subtype.val : PhysicalPrefix (d+1) j → Fin (d+1))
  have h := (ρ.domRestrict P.W).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at h
  change finrank K (prefixErrors P.W j)+finrank K (ρ.domRestrict P.W).ker=finrank K P.W at h
  rw [rankW,rankj] at h
  have zero : finrank K (ρ.domRestrict P.W).ker=0 :=
    Nat.add_left_cancel (h.trans (Nat.add_zero g).symm)
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp zero)

/-- The two actual preceding prefixes admit compatible literal state
projections: if neither sees the last error no deletion is needed; if
only the later one sees it, a later pivot leaves the earlier state
unchanged; if both see it, the same earlier pivot is deleted in both.
The compatibility is a commuting equation for the physical row reads. -/
theorem ResidualBand.first_deficient_preceding_projection_pair_of_two
    (P : ResidualBand K d g) (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 2≤g) (near : 2*g*g+5*g≤d+1) (a b : ℕ) :
    let T := P.bandTransport.vecMulLinear
    let C := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C ⊓ annih P.W
    let e := rowEnd T Y
    a=e (g-2)+1 →
    b=e (g-1) →
    rowIngress T 0 (e (g-1)+1) (e g) < g →
    let A := PhysicalPrefix (d+1) a
    let B := PhysicalPrefix (d+1) b
    let u := finrank K (prefixErrors P.W a)
    let v := finrank K (prefixErrors P.W b)
    ∃ ab : a≤b,
      let f := physicalPrefixInclusion (n := d+1) ab
      let R := physicalPrefixRestriction (K := K) (n := d+1) ab
      (u=g-1 ∧ v=g-1) ∨
      (v=g ∧ ∃ w∈P.W, w∈annih (rowGraph T 0 a) ∧ w∈annih (rowGraph T 0 b) ∧
        let wA : A → K := fun i => w i.val
        let wB : B → K := fun i => w i.val
        wA∈(prefixPrimitive P.primitiveMatrix P.W a).ker ∧
        wB∈(prefixPrimitive P.primitiveMatrix P.W b).ker ∧
        ((u=g-1 ∧ wA=0 ∧ ∃ p : B, wB p≠0 ∧
            ∃ j : A ↪ {i : B // i≠p}, (∀ i, (j i).val=f i) ∧
              (LinearMap.funLeft K K j).comp (deleteAlong wB p)=R) ∨
         (u=g ∧ ∃ p : A, wA p≠0 ∧ wB (f p)≠0 ∧
            ∃ j : {i : A // i≠p} ↪ {i : B // i≠f p}, (∀ i, (j i).val=f i.val) ∧
              (LinearMap.funLeft K K j).comp (deleteAlong wB (f p))=(deleteAlong wA p).comp R))) := by
  classical
  intro T C Y e ha hb short A B u v
  obtain ⟨low,mid,high,_,_,width⟩ :=
    P.first_deficient_preceding_error_dimensions_of_two origin top tri large near short
  change g-1 ≤ finrank K (prefixErrors P.W (e (g-2)+1)) at low
  change finrank K (prefixErrors P.W (e (g-2)+1)) ≤ finrank K (prefixErrors P.W (e (g-1))) at mid
  change finrank K (prefixErrors P.W (e (g-1))) ≤ g at high
  change e (g-1)=(e (g-2)+1)+2*(g-1)+
    (finrank K (prefixErrors P.W (e (g-1)))-finrank K (prefixErrors P.W (e (g-2)+1))) at width
  rw [← ha] at low
  rw [← hb] at high
  rw [← ha,← hb] at mid width
  change g-1≤u at low
  change u≤v at mid
  change v≤g at high
  change b=a+2*(g-1)+(v-u) at width
  have ab : a≤b := by omega
  have aPos : 0<a := by rw [ha]; exact Nat.succ_pos _
  have bLast : b≤d+1 := by rw [hb]; exact rowEnd_le _
  let f := physicalPrefixInclusion (n := d+1) ab
  let R := physicalPrefixRestriction (K := K) (n := d+1) ab
  refine ⟨ab,?_⟩
  change (u=g-1 ∧ v=g-1) ∨ _
  by_cases hv : v=g
  · right
    refine ⟨hv,?_⟩
    have rkW : finrank K P.W=g :=
      (P.first_deficient_block tri origin top (by omega : 2≤g) near short).1
    let Z := P.W ⊓ annih (rowGraph T 0 b)
    have line := (P.first_deficient_preceding_invisible_line_of_two origin top tri large near short).2
    change finrank K (P.W ⊓ annih (rowGraph T 0 (e (g-1))) : Submodule K (Fin (d+1) → K))=1 at line
    rw [← hb] at line
    obtain ⟨w,hwZ,nonzero⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (Submodule.one_le_finrank_iff.mp line.ge)
    have hw : w∈P.W := hwZ.1
    have wLb : w∈annih (rowGraph T 0 b) := hwZ.2
    have wLa : w∈annih (rowGraph T 0 a) := annih_antitone (rowGraph_mono ab) wLb
    let wA : A → K := fun i => w i.val
    let wB : B → K := fun i => w i.val
    have kerA : wA∈(prefixPrimitive P.primitiveMatrix P.W a).ker :=
      P.anchored_prefix_primitive_of_invisible origin top tri aPos (ab.trans bLast) w hw wLa
    have kerB : wB∈(prefixPrimitive P.primitiveMatrix P.W b).ker :=
      P.anchored_prefix_primitive_of_invisible origin top tri (aPos.trans_le ab) bLast w hw wLb
    have visible (j : ℕ) (r : finrank K (prefixErrors P.W j)=g) :
        (fun i : PhysicalPrefix (d+1) j => w i.val)≠0 := by
      intro z
      let w₀ : P.W := ⟨w,hw⟩
      have eq := visibleFull_inj P j rkW r (show
        ((LinearMap.funLeft K K (Subtype.val : PhysicalPrefix (d+1) j → Fin (d+1))).domRestrict P.W) w₀ =
        ((LinearMap.funLeft K K (Subtype.val : PhysicalPrefix (d+1) j → Fin (d+1))).domRestrict P.W) 0
        from by rw [map_zero]; exact z)
      exact nonzero (congrArg Subtype.val eq)
    refine ⟨w,hw,wLa,wLb,kerA,kerB,?_⟩
    by_cases hu : u=g
    · right
      have wn : wA≠0 := visible a hu
      obtain ⟨p,hp⟩ : ∃ p, wA p≠0 := by
        by_contra! absent
        exact wn (funext absent)
      let j : {i : A // i≠p} ↪ {i : B // i≠f p} :=
        ⟨fun i => ⟨f i.val, fun eq => i.property (f.injective eq)⟩,
          fun _ _ eq => Subtype.ext (f.injective (congrArg Subtype.val eq))⟩
      exact ⟨hu,p,hp,hp,j,fun _ => rfl,rfl⟩
    · left
      have less : u<v := by omega
      obtain ⟨w',hw',invis',head',nz'⟩ :=
        P.first_deficient_preceding_supported_invisible_of_two origin top tri large near a b ha hb short less
      have w'ne : w'≠0 := fun eq => nz' (by rw [eq]; rfl)
      have eq : Z=K ∙ w' := by
        symm
        apply Submodule.eq_of_le_of_finrank_le
        · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨hw',invis'⟩)
        · rw [finrank_span_singleton w'ne]
          exact line.le
      have inSpan : w∈K ∙ w' := eq.le hwZ
      obtain ⟨s,sw⟩ := Submodule.mem_span_singleton.mp inSpan
      have zA : wA=0 := by
        funext i
        change w i.val=0
        rw [← sw,Pi.smul_apply,head' _ i.property.2,smul_zero]
      have nzB : wB≠0 := visible b hv
      obtain ⟨p,hp⟩ : ∃ p, wB p≠0 := by
        by_contra! absent
        exact nzB (funext absent)
      have z (i : A) : wB (f i)=0 := congrFun zA i
      let j : A ↪ {i : B // i≠p} :=
        ⟨fun i => ⟨f i, fun eq => hp (eq ▸ z i)⟩,
          fun _ _ eq => f.injective (congrArg Subtype.val eq)⟩
      refine ⟨by omega,zA,p,hp,j,fun _ => rfl,?_⟩
      apply LinearMap.ext
      intro r
      funext i
      change deleteAlong wB p r (j i)=r (f i)
      rw [deleteAlong_apply]
      change r (f i)-r p*(wB (f i)/wB p)=r (f i)
      rw [z,zero_div,mul_zero,sub_zero]
  · left
    exact ⟨by omega,by omega⟩

theorem ResidualBand.first_deficient_preceding_projection_pair
    (P : ResidualBand K d g) (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 3≤g) (near : 2*g*g+5*g≤d+1) (a b : ℕ) :
    let T := P.bandTransport.vecMulLinear
    let C := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C ⊓ annih P.W
    let e := rowEnd T Y
    a=e (g-2)+1 →
    b=e (g-1) →
    rowIngress T 0 (e (g-1)+1) (e g) < g →
    let A := PhysicalPrefix (d+1) a
    let B := PhysicalPrefix (d+1) b
    let u := finrank K (prefixErrors P.W a)
    let v := finrank K (prefixErrors P.W b)
    ∃ ab : a≤b,
      let f := physicalPrefixInclusion (n := d+1) ab
      let R := physicalPrefixRestriction (K := K) (n := d+1) ab
      (u=g-1 ∧ v=g-1) ∨
      (v=g ∧ ∃ w∈P.W, w∈annih (rowGraph T 0 a) ∧ w∈annih (rowGraph T 0 b) ∧
        let wA : A → K := fun i => w i.val
        let wB : B → K := fun i => w i.val
        wA∈(prefixPrimitive P.primitiveMatrix P.W a).ker ∧
        wB∈(prefixPrimitive P.primitiveMatrix P.W b).ker ∧
        ((u=g-1 ∧ wA=0 ∧ ∃ p : B, wB p≠0 ∧
            ∃ j : A ↪ {i : B // i≠p}, (∀ i, (j i).val=f i) ∧
              (LinearMap.funLeft K K j).comp (deleteAlong wB p)=R) ∨
         (u=g ∧ ∃ p : A, wA p≠0 ∧ wB (f p)≠0 ∧
            ∃ j : {i : A // i≠p} ↪ {i : B // i≠f p}, (∀ i, (j i).val=f i.val) ∧
              (LinearMap.funLeft K K j).comp (deleteAlong wB (f p))=(deleteAlong wA p).comp R))) := by
  exact P.first_deficient_preceding_projection_pair_of_two origin top tri (by omega : 2≤g) near a b

end RKResearch.Certified.Graded.Chronological
