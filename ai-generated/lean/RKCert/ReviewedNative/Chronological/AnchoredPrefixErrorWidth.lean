module

public import RKCert.ReviewedNative.Chronological.AnchoredPrefixKernel
import Mathlib.Tactic.FieldSimp
import Lean.Elab.Tactic.Omega

public section

/-! # The physical prefix error dimension is exactly the paid codimension

The omitted virtual coordinate is free for annihilating the
divided-power seed, but not for changing an error read. This turns
the anchored dimension payment into an exact equality on every
physical prefix, including those before the terminal block. -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Module Reverse
open scoped Matrix

variable {K : Type*} [Field K] {n c d g : ℕ}

theorem prefix_pairing_omit_origin
    (u v : Fin n → K) (supported : u ∈ rowPrefix K n c)
    (origin : ∀ i : Fin n, i.val=0 → v i=0) :
    row u v = row (fun i : PhysicalPrefix n c => u i.val) (fun i => v i.val) := by
  classical
  rw [row_apply,row_apply]
  change (∑ i, u i*v i)=∑ i : PhysicalPrefix n c, u i.val*v i.val
  have off : (∑ i : {i : Fin n // ¬(0 < i.val ∧ i.val < c)}, u i.val*v i.val)=0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases h : i.val.val<c
    · rw [origin _ (by have := i.property; omega),mul_zero]
    · rw [mem_rowPrefix.mp supported _ h,zero_mul]
  have sum := Fintype.sum_subtype_add_sum_subtype (fun i : Fin n => 0 < i.val ∧ i.val < c) (fun i => u i*v i)
  rw [off,add_zero] at sum
  exact sum.symm

/-- A physical dual error row has a unique supported virtual
extension annihilating the extra seed. -/
theorem physicalPrefix_annihilator_restriction
    (W : Submodule K (Fin n → K)) (p : Fin n → K)
    (hn : 0<n) (start : 0<c)
    (origin : ∀ w∈W, w ⟨0,hn⟩=0) (nonzero : p ⟨0,hn⟩ ≠ 0) :
    let R := (LinearMap.funLeft K K (Subtype.val : PhysicalPrefix n c → Fin n))
    let U := rowPrefix K n c ⊓ annih (W ⊔ K ∙ p)
    U.map R = annih (prefixErrors W c) ∧ Function.Injective (R.domRestrict U) := by
  classical
  intro R U
  let o : Fin n := ⟨0,hn⟩
  let f : PhysicalPrefix n c ↪ Fin n := ⟨Subtype.val,Subtype.val_injective⟩
  have orig (w) (hw : w∈W) (i : Fin n) (hi : i.val=0) : w i=0 := by
    rw [show i=o from Fin.ext hi]
    exact origin w hw
  have into : U.map R ≤ annih (prefixErrors W c) := by
    rintro _ ⟨u,hu,rfl⟩
    apply mem_annih.mpr
    rintro _ ⟨w,hw,rfl⟩
    change row (fun i : PhysicalPrefix n c => u i.val) (fun i => w i.val) = 0
    rw [← prefix_pairing_omit_origin u w hu.1 (orig w hw)]
    exact mem_annih.mp hu.2 _ (Submodule.mem_sup_left hw)
  have onto : annih (prefixErrors W c) ≤ U.map R := by
    intro u hu
    let v := extendColumn f u
    let s := -row v p/p o
    let e : Fin n → K := Pi.single o 1
    have vR : R v=u := by
      funext i
      exact f.injective.extend_apply u 0 i
    have vSupp : v∈rowPrefix K n c := by
      apply mem_rowPrefix.mpr
      intro i hi
      have off : ¬∃ j, f j=i := by
        rintro ⟨j,rfl⟩
        exact hi j.property.2
      change Function.extend f u 0 i=0
      rw [Function.extend_apply' _ _ _ off,Pi.zero_apply]
    have eSupp : e∈rowPrefix K n c := by
      apply mem_rowPrefix.mpr
      intro i hi
      apply Pi.single_eq_of_ne
      intro h
      subst i
      exact hi start
    have eR : R e=0 := by
      funext i
      exact Pi.single_eq_of_ne (fun h => (Nat.ne_of_gt i.property.1) (congrArg Fin.val h)) _
    have ePair (w : Fin n → K) : row e w=w o := by rw [row_apply,single_dotProduct,one_mul]
    have vPair (w : Fin n → K) (hw : w∈W) : row v w=0 := by
      rw [prefix_pairing_omit_origin v w vSupp (orig w hw), show (fun i => v i.val)=u from vR]
      exact mem_annih.mp hu _ ⟨w,hw,rfl⟩
    have pPair : row (v+s • e) p=0 := by
      rw [row_apply,add_dotProduct,smul_dotProduct,← row_apply,← row_apply,ePair,smul_eq_mul]
      change row v p + (-row v p / p o)*p o=0
      rw [div_mul_cancel₀ _ nonzero,add_neg_cancel]
    refine ⟨v+s • e,⟨(rowPrefix K n c).add_mem vSupp ((rowPrefix K n c).smul_mem s eSupp),?_⟩,?_⟩
    · change v+s • e ∈ annih (W ⊔ K ∙ p)
      apply mem_annih.mpr
      intro z hz
      obtain ⟨w,hw,x,hx,rfl⟩ := Submodule.mem_sup.mp hz
      obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [map_add,map_smul,pPair,smul_zero,add_zero,row_apply,add_dotProduct,smul_dotProduct,
        ← row_apply,← row_apply,vPair w hw,ePair,origin w hw,smul_zero,add_zero]
    · rw [map_add,map_smul,eR,smul_zero,add_zero,vR]
  refine ⟨le_antisymm into onto,LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr ?_)⟩
  intro u hu
  apply (Submodule.mem_bot K).mpr
  apply Subtype.ext
  have point (i : Fin n) (io : i≠o) : u.val i=0 := by
    by_cases h : i.val<c
    · let j : PhysicalPrefix n c := ⟨i,Nat.pos_of_ne_zero (fun eq => io (Fin.ext eq)),h⟩
      exact congrFun (LinearMap.mem_ker.mp hu) j
    · exact mem_rowPrefix.mp u.property.1 i h
  have form : u.val=u.val o • Pi.single o (1:K) := by
    funext i
    by_cases h : i=o
    · subst i
      rw [Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one]
    · rw [point i h,Pi.smul_apply,Pi.single_eq_of_ne h,smul_zero]
  have hp := mem_annih.mp u.property.2 p (Submodule.mem_sup_right (Submodule.mem_span_singleton_self p))
  rw [form,row_apply,smul_dotProduct,single_dotProduct,one_mul,smul_eq_mul] at hp
  rw [form,(mul_eq_zero.mp hp).resolve_right nonzero,zero_smul]
  rfl

private theorem seed_nonzero_at_origin (P : ResidualBand K d g)
    (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid) (tri : ∀ i j, i.val<j.val → P.B i j=0) :
    (P.basisMatrix.col 0) 0 ≠ 0 := by
  classical
  intro z
  let e : Fin (d+1) → K := Pi.single 0 1
  have eZero : e 0=1 := by simp [e]
  let R := annih P.primitiveSpace
  let C := R.map P.primitiveMatrix.vecMulLinear
  have er : e∈R := by
    apply mem_annih.mpr
    intro v hv
    change v ∈ P.W ⊔ K ∙ P.basisMatrix.col 0 at hv
    obtain ⟨w,hw,x,hx,rfl⟩ := Submodule.mem_sup.mp hv
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [row_apply,single_dotProduct,one_mul,Pi.add_apply,Pi.smul_apply,origin w hw,z,smul_zero,add_zero]
  have b0 : P.B 0 0 ≠ 0 := by
    intro zero
    have h := mem_annih.mp er _ (P.bandPrimitive_mem e)
    rw [row_apply,single_dotProduct,one_mul,Pi.sub_apply] at h
    change 1-(∑ j, P.B 0 j*(P.bandTransport.mulVecLin e) j)=0 at h
    have s : (∑ j, P.B 0 j*(P.bandTransport.mulVecLin e) j)=0 := by
      apply Finset.sum_eq_zero
      intro j _
      by_cases h : j=0
      · rw [h,zero,zero_mul]
      · rw [tri 0 j (Nat.pos_of_ne_zero (fun q => h (Fin.ext q))),zero_mul]
    rw [s,sub_zero] at h
    exact one_ne_zero h
  have eq : P.primitiveMatrix.vecMulLinear e = P.B 0 0 • e := by
    funext i
    rw [Matrix.vecMulLinear_apply,Matrix.single_one_vecMul,Matrix.row_apply,Pi.smul_apply]
    by_cases z : i=0
    · subst i
      change P.B 0 0 = P.B 0 0 * e 0
      rw [eZero,mul_one]
    · change P.B 0 i = P.B 0 0 * e i
      rw [tri 0 i (Nat.pos_of_ne_zero (fun q => z (Fin.ext q))),
        show e i=0 from Pi.single_eq_of_ne z _,mul_zero]
  have ec : e∈C := by
    have b : P.primitiveMatrix.vecMulLinear e∈C := ⟨e,er,rfl⟩
    have r := C.smul_mem (P.B 0 0)⁻¹ b
    rwa [eq,smul_smul,inv_mul_cancel₀ b0,one_smul] at r
  apply (P.anchored_rows (e := 0) tri origin top).anchor
  intro w hw
  have form : w=w 0 • e := by
    funext i
    by_cases z : i=0
    · subst i
      change w 0=w 0*e 0
      rw [eZero,mul_one]
    · change w i=w 0*e i
      rw [mem_rowPrefix.mp hw i (by have := Nat.pos_of_ne_zero (fun q => z (Fin.ext q)); omega),
        show e i=0 from Pi.single_eq_of_ne z _,mul_zero]
  rw [form]
  exact C.smul_mem _ ec

/-- At a positive cut the supported actual primitive source is
exactly the physical error annihilator, with a unique virtual lift. -/
theorem ResidualBand.anchored_prefix_source_duality (P : ResidualBand K d g)
    (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0) (start : 0<c) :
    let R := LinearMap.funLeft K K (Subtype.val : PhysicalPrefix (d+1) c → Fin (d+1))
    let U := rowPrefix K (d+1) c ⊓ annih P.primitiveSpace
    U.map R = annih (prefixErrors P.W c) ∧ Function.Injective (R.domRestrict U) :=
  physicalPrefix_annihilator_restriction P.W (P.basisMatrix.col 0) (Nat.succ_pos d) start
    origin (seed_nonzero_at_origin P origin top tri)

/-- The paid prefix primitive rank plus the visible error rank is
exactly the number of physical rows. No full-error detection is
assumed, so this applies on the earlier plateau. -/
theorem ResidualBand.anchored_prefix_error_width (P : ResidualBand K d g)
    (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0) (start : 0<c) (cut : c≤d+1) :
    rowKappa P.bandTransport.vecMulLinear
      ((annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear) 0 c +
      finrank K (prefixErrors P.W c) = c-1 := by
  classical
  let R := LinearMap.funLeft K K (Subtype.val : PhysicalPrefix (d+1) c → Fin (d+1))
  let U := rowPrefix K (d+1) c ⊓ annih P.primitiveSpace
  obtain ⟨eq,inj⟩ : U.map R=annih (prefixErrors P.W c) ∧ Function.Injective (R.domRestrict U) :=
    P.anchored_prefix_source_duality origin top tri start
  have h := LinearMap.finrank_range_of_inj inj
  rw [LinearMap.range_domRestrict,eq] at h
  have hRank := (P.anchored_rows (e := 0) tri origin top).rank c
  change rowKappa P.bandTransport.vecMulLinear
      ((annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear) 0 c = finrank K U at hRank
  have size := finrank_annih (prefixErrors P.W c)
  let f : PhysicalPrefix (d+1) c ≃ Fin (c-1) :=
    { toFun := fun i => ⟨i.val.val-1,by have := i.property; omega⟩
      invFun := fun i => ⟨⟨1+i.val,by omega⟩,by dsimp only; omega⟩
      left_inv := fun i => Subtype.ext (Fin.ext (Nat.add_sub_of_le i.property.1))
      right_inv := fun i => Fin.ext (Nat.add_sub_cancel_left 1 i.val) }
  rw [← (Fintype.card_congr f).trans (Fintype.card_fin _),hRank,← h,add_comm]
  exact size

end RKResearch.Certified.Graded.Chronological
