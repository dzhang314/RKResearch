module

public import RKCert.ReviewedNative.Chronological.AnchoredPrefixZeroPropagation
public import RKCert.ReviewedNative.Chronological.RationalRegularResidueRead
import RKCert.ReviewedNative.Chronological.AnchoredPrecedingErrorDimensions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

public section

/-! # Selecting the first full-visible physical prefix and its literal line -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Module

variable {K : Type*} [Field K]

private theorem prefix_error_kernel_rank {n : ℕ} (W : Submodule K (Fin n → K)) (j : ℕ) :
    let ρ := LinearMap.funLeft K K (Subtype.val : PhysicalPrefix n j → Fin n)
    finrank K (prefixErrors W j)+finrank K (ρ.domRestrict W).ker=finrank K W := by
  intro ρ
  have rank := (ρ.domRestrict W).finrank_range_add_finrank_ker
  rwa [LinearMap.range_domRestrict] at rank

/-- Given the two already-established preceding outcomes (zero with
one error not yet visible, or a literal error line with full
visibility), take the first full-visible cut. In the zero branch
the state remains zero until its last physical coordinate; in the
line branch one just restricts the same state and error. The
coefficient is read from an actual nonzero physical pivot. -/
theorem physicalPrefix_first_full_visible_line
    {n b h c g : ℕ} {κ β : Type*} [Fintype κ] [DecidableEq κ] [Fintype β] [DecidableEq β]
    (b0 : 0<b) (bh : b≤h) (hc : h≤c) (hn : h≤n) (g0 : 0<g)
    (M : Matrix (Fin n) (Fin n) K) (tri : ∀ i j, i.val<j.val → M i j=0)
    (x : Fin n → K) (W : Submodule K (Fin n → K))
    (rankW : finrank K W=g) (visibleH : finrank K (prefixErrors W h)=g)
    (Cl : ((PhysicalPrefix n c → K) ⧸ prefixErrors W c) ≃ₗ[K] (κ → K))
    (U : Matrix (PhysicalPrefix n c) β (RatFunc K)) (G : Matrix β β (RatFunc K)) (unit : IsUnit G) :
    let τ := algebraMap K (RatFunc K)
    let Q := (Cl.toLinearMap.comp (prefixErrors W c).mkQ).toMatrix'
    let D := (Cl.toLinearMap.comp (prefixPrimitive M W c)).toMatrix'
    let T := (Cl.toLinearMap.comp (prefixClock x W c)).toMatrix'
    let B := PhysicalPrefix n b
    let UB := U.submatrix (physicalPrefixInclusion (bh.trans hc)) id
    T.map τ*U=(RatFunc.X : RatFunc K) • (D.map τ*U) →
    Q.map τ*U.map (parameterShift (1:K))*G=T.map τ*U →
    ((finrank K (prefixErrors W b)=g-1 ∧ UB=0) ∨
      (finrank K (prefixErrors W b)=g ∧ ∃ w∈W, w≠0 ∧
        ∃ l : β → RatFunc K, UB=vecMulVec (τ ∘ (fun i : B => w i.val)) l)) →
    ∃ (F : ℕ) (Fh : F≤h), finrank K (prefixErrors W F)=g ∧
      (∀ j<F, finrank K (prefixErrors W j)<g) ∧
      ∃ w∈W, ∃ p : PhysicalPrefix n F, w p.val≠0 ∧
        let UF := U.submatrix (physicalPrefixInclusion (Fh.trans hc)) id
        let l : β → RatFunc K := fun j => τ ((w p.val)⁻¹)*UF p j
        UF=vecMulVec (τ ∘ (fun i : PhysicalPrefix n F => w i.val)) l := by
  classical
  intro τ Q D T B UB pen tr branch
  let r (j : ℕ) := finrank K (prefixErrors W j)
  have ex : ∃ t, r t=g := ⟨h,visibleH⟩
  let F := Nat.find ex
  have visible : r F=g := Nat.find_spec ex
  have Fh : F≤h := Nat.find_min' ex visibleH
  have cap (j : ℕ) : r j≤g := (Submodule.finrank_map_le _ _).trans rankW.le
  have early (j : ℕ) (lt : j<F) : r j<g := lt_of_le_of_ne (cap j) (Nat.find_min ex lt)
  refine ⟨F,Fh,visible,early,?_⟩
  let I := PhysicalPrefix n F
  let f := physicalPrefixInclusion (n := n) (Fh.trans hc)
  let UF := U.submatrix f id
  let ρ := LinearMap.funLeft K K (Subtype.val : I → Fin n)
  have full : Function.Injective (ρ.domRestrict W) := by
    have sum := prefix_error_kernel_rank W F
    change r F+finrank K (ρ.domRestrict W).ker=finrank K W at sum
    rw [visible,rankW] at sum
    have z : finrank K (ρ.domRestrict W).ker=0 := Nat.add_left_cancel (sum.trans (Nat.add_zero _).symm)
    exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp z)
  have findPivot (w : Fin n → K) (hw : w∈W) (wn : w≠0) : ∃ p : I, w p.val≠0 := by
    by_contra! all
    have eq : ρ.domRestrict W ⟨w,hw⟩=ρ.domRestrict W 0 := by
      rw [map_zero]
      exact funext all
    exact wn (congrArg Subtype.val (full eq))
  have finish (w : Fin n → K) (hw : w∈W) (wn : w≠0) (l : β → RatFunc K)
      (eq : UF=vecMulVec (τ ∘ (fun i : I => w i.val)) l) :
      ∃ w∈W, ∃ p : I, w p.val≠0 ∧
        UF=vecMulVec (τ ∘ (fun i : I => w i.val)) (fun j => τ ((w p.val)⁻¹)*UF p j) := by
    obtain ⟨p,hp⟩ := findPivot w hw wn
    refine ⟨w,hw,p,hp,?_⟩
    have line : l=(fun j => τ ((w p.val)⁻¹)*UF p j) := by
      funext j
      have q := congrArg (fun M : Matrix I β (RatFunc K) => M p j) eq
      change UF p j=τ (w p.val)*l j at q
      rw [q,← mul_assoc,← map_mul,inv_mul_cancel₀ hp,map_one,one_mul]
    exact eq.trans (congrArg (vecMulVec (τ ∘ (fun i : I => w i.val))) line)
  rcases branch with ⟨under,zero⟩ | ⟨atB,w,hw,wn,l,line⟩
  · have ltBF : b<F := by
      by_contra! le
      have hi := prefixErrors_finrank_mono W le
      change r F≤r b at hi
      change r b=g-1 at under
      rw [visible,under] at hi
      omega
    let k := F-1
    have kF : k+1=F := Nat.sub_add_cancel (by omega)
    have bk : b≤k := by omega
    have kh : k≤h := by omega
    have kb : k≤c := kh.trans hc
    have rk : ∀ j, b≤j → j≤k → r j=r b := by
      intro j bj jk
      have lo := prefixErrors_finrank_mono W bj
      have up := early j (by omega)
      change r b≤r j at lo
      change r b=g-1 at under
      omega
    have kp : U.submatrix (physicalPrefixInclusion kb) id=0 :=
      physicalPrefix_zero_through_equal_error_ranks bk kb b0 (kh.trans hn) M tri x W Cl U G unit rk pen tr zero
    let R := LinearMap.funLeft K K (Subtype.val : PhysicalPrefix n k → Fin n)
    have sum := prefix_error_kernel_rank W k
    change r k+finrank K (R.domRestrict W).ker=finrank K W at sum
    have under' : r b=g-1 := under
    rw [rk k bk le_rfl,under',rankW] at sum
    have dim : finrank K (R.domRestrict W).ker=1 :=
      Nat.add_left_cancel (sum.trans (Nat.sub_add_cancel (by omega : 1≤g)).symm)
    obtain ⟨v,hv,nonzero⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (Submodule.one_le_finrank_iff.mp dim.ge)
    let w : Fin n → K := v.val
    have hw : w∈W := v.property
    have wn : w≠0 := fun q => nonzero (Subtype.ext q)
    have wPre : R w=0 := LinearMap.mem_ker.mp hv
    let p : I := ⟨⟨k,Nat.lt_of_lt_of_le (by omega : k<F) (Fh.trans hn)⟩,
      b0.trans_le bk,by change k<F; omega⟩
    have off (i : I) (ne : i≠p) : i.val.val<k := by
      have nEq : i.val.val≠k := fun eq => ne (Subtype.ext (Fin.ext eq))
      have lt := i.property.2
      omega
    have wOnly (i : I) (ne : i≠p) : w i.val=0 :=
      congrFun wPre ⟨i.val,i.property.1,off i ne⟩
    have uOnly (i : I) (ne : i≠p) (j : β) : UF i j=0 :=
      congrArg (fun A : Matrix (PhysicalPrefix n k) β (RatFunc K) =>
        A ⟨i.val,i.property.1,off i ne⟩ j) kp
    have hp : w p.val≠0 := by
      obtain ⟨i,hi⟩ := findPivot w hw wn
      by_cases eq : i=p
      · rwa [eq] at hi
      · exact (hi (wOnly i eq)).elim
    let l : β → RatFunc K := fun j => τ ((w p.val)⁻¹)*UF p j
    refine ⟨w,hw,p,hp,?_⟩
    ext i j
    by_cases eq : i=p
    · subst i
      change UF p j=τ (w p.val)*(τ ((w p.val)⁻¹)*UF p j)
      rw [← mul_assoc,← map_mul,mul_inv_cancel₀ hp,map_one,one_mul]
    · change UF i j=τ (w i.val)*l j
      rw [uOnly i eq,wOnly i eq,map_zero,zero_mul]
  · have Fb : F≤b := Nat.find_min' ex atB
    apply finish w hw wn l
    ext i j
    exact congrArg (fun M : Matrix B β (RatFunc K) =>
      M (physicalPrefixInclusion Fb i) j) line

/-- When earlier coordinates already detect all later errors,
their two error spaces have the same dimension. -/
theorem prefixErrors_finrank_eq_of_disjoint_restriction {n a b : ℕ}
    (W : Submodule K (Fin n → K)) (ab : a≤b)
    (detect : Disjoint (prefixErrors W b)
      (physicalPrefixRestriction (K := K) (n := n) ab).ker) :
    finrank K (prefixErrors W a)=finrank K (prefixErrors W b) := by
  let V := prefixErrors W b
  let R := physicalPrefixRestriction (K := K) (n := n) ab
  have inj : Function.Injective (R.domRestrict V) := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro v hv
    apply (Submodule.mem_bot K).mpr
    apply Subtype.ext
    exact Submodule.disjoint_def.mp detect v.val v.property
      (LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hv))
  have mapR : V.map R=prefixErrors W a := by
    apply le_antisymm
    · rintro _ ⟨_,⟨w,hw,rfl⟩,rfl⟩
      exact ⟨w,hw,rfl⟩
    · rintro _ ⟨w,hw,rfl⟩
      exact ⟨_,⟨w,hw,rfl⟩,rfl⟩
  have dim := LinearMap.finrank_range_of_inj inj
  rw [LinearMap.range_domRestrict,mapR] at dim
  exact dim

/-- Equal error dimensions retain the nonzero terminal clock residue on
the same selected visible line. The literal clock and primitive reads of
the line then lift into the same error space. -/
theorem physicalPrefix_visible_line_clock_residue
    {n F h c : ℕ} {κ β : Type*} [Fintype κ] [DecidableEq κ] [Fintype β]
    (Fh : F≤h) (hc : h≤c)
    (M : Matrix (Fin n) (Fin n) K) (tri : ∀ i j, i.val<j.val → M i j=0)
    (clk : Fin n → K) (W : Submodule K (Fin n → K))
    (L : ((PhysicalPrefix n c → K) ⧸ prefixErrors W c) ≃ₗ[K] (κ → K))
    (U : Matrix (PhysicalPrefix n c) β (RatFunc K)) (G : Matrix β β (RatFunc K))
    (w : Fin n → K) (hw : w∈W) (p : PhysicalPrefix n F)
    (rank : finrank K (prefixErrors W F)=finrank K (prefixErrors W c)) :
    let τ := algebraMap K (RatFunc K)
    let I := PhysicalPrefix n c
    let A := PhysicalPrefix n F
    let fc := Fh.trans hc
    let iF := physicalPrefixInclusion (n := n) fc
    let UF := U.submatrix iF id
    let l : β → RatFunc K := fun j => τ ((w p.val)⁻¹)*UF p j
    let wF : A → K := fun i => w i.val
    let x := fun i : I => clk i.val
    let G₀ := regularTransferLeading G
    let Q := (L.toLinearMap.comp (prefixErrors W c).mkQ).toMatrix'
    let D := (L.toLinearMap.comp (prefixPrimitive M W c)).toMatrix'
    let T := (L.toLinearMap.comp (prefixClock clk W c)).toMatrix'
    T.map τ*U=(RatFunc.X : RatFunc K) • (D.map τ*U) →
    Q.map τ*U.map (parameterShift (1:K))*G=T.map τ*U →
    (∀ i : PhysicalPrefix n h, ∀ j, (U (physicalPrefixInclusion hc i) j).intDegree≤0) →
    (∀ i j, (G i j).intDegree≤0) →
    UF=vecMulVec (τ ∘ wF) l →
    (∃ (ξ : K) (z : β → K), z≠0 ∧ G₀ *ᵥ z=ξ • z ∧
      let eC : I → K := fun i =>
        (fun j => infinityResidue ((rationalRowShift G (U i)-x i • U i) j)) ⬝ᵥ z
      eC∈prefixErrors W c ∧ eC≠0) →
    (∃ (ξ : K) (z : β → K), G₀ *ᵥ z=ξ • z ∧ (infinityResidue ∘ l) ⬝ᵥ z≠0) ∧
    (∃ wX∈W, ∀ i : A, clk i.val*w i.val=wX i.val) ∧
    wF∈(prefixPrimitive M W F).ker := by
  classical
  intro τ I A fc iF UF l wF x G₀ Q D T penCol tr regHead regG line witness
  let l₀ := infinityResidue ∘ l
  have regF (i : A) (j : β) : (UF i j).intDegree≤0 := regHead (physicalPrefixInclusion Fh i) j
  have regL (j : β) : (l j).intDegree≤0 := by
    change ((algebraMap K (RatFunc K)) ((w p.val)⁻¹)*UF p j).intDegree≤0
    rw [RatFunc.algebraMap_eq_C]
    exact rational_intDegree_mul_le_of_nonneg le_rfl (RatFunc.intDegree_C _).le (regF p j)
  have const (i : A) : infinityResidue ∘ UF i=w i.val • l₀ := by
    funext j
    change infinityResidue (UF i j)=w i.val*infinityResidue (l j)
    rw [line]
    change infinityResidue ((algebraMap K (RatFunc K)) (w i.val)*l j)=_
    rw [RatFunc.algebraMap_eq_C,infinityResidue_mul (RatFunc.intDegree_C _).le (regL j),infinityResidue_const]
  obtain ⟨ξ,z,_,eig,err,errNZ⟩ := witness
  change regularTransferLeading G *ᵥ z=ξ • z at eig
  let errC : I → K := fun i =>
    (fun j => infinityResidue ((rationalRowShift G (U i)-x i • U i) j)) ⬝ᵥ z
  obtain ⟨w0,hw0,ew⟩ := err
  change (fun i : I => w0 i.val)=errC at ew
  have errHead : (fun i : A => errC (iF i))≠0 := by
    intro zero
    have hz : errC∈(physicalPrefixRestriction (K := K) (n := n) fc).ker :=
      LinearMap.mem_ker.mpr zero
    exact errNZ (Submodule.disjoint_def.mp
      (prefix_errors_disjoint_of_equal_finrank W fc rank) errC
      ⟨w0,hw0,ew⟩ hz)
  let s := l₀ ⬝ᵥ z
  have errRead (i : A) : errC (iF i)=ξ*(w i.val*s)-clk i.val*(w i.val*s) := by
    have shiftEq := rationalRowShift_regular_constant G regG (UF i) (regF i) (clk i.val)
    change errC (iF i)=_
    change (fun j => infinityResidue ((rationalRowShift G (UF i)-clk i.val • UF i) j)) ⬝ᵥ z=_
    rw [shiftEq,const]
    simp only [sub_dotProduct,← Matrix.dotProduct_mulVec,eig,dotProduct_smul,
      smul_dotProduct,smul_eq_mul]
    rfl
  have s0 : s≠0 := by
    intro z0
    apply errHead
    funext i
    rw [errRead,z0,mul_zero,mul_zero,mul_zero,sub_zero,Pi.zero_apply]
  let wX := ξ • w-s⁻¹ • w0
  have lift : ∃ wX∈W, ∀ i : A, clk i.val*w i.val=wX i.val := by
    refine ⟨wX,W.sub_mem (W.smul_mem _ hw) (W.smul_mem _ hw0),?_⟩
    intro i
    have eq := congrFun ew (iF i)
    change w0 i.val=errC (iF i) at eq
    change clk i.val*w i.val=ξ*w i.val-s⁻¹*w0 i.val
    rw [eq,errRead]
    field_simp [s0]
    ring
  obtain ⟨j,j0⟩ : ∃ j, l₀ j≠0 := by
    by_contra! all
    have zero : l₀=0 := funext all
    exact s0 (by change l₀ ⬝ᵥ z=0; rw [zero,zero_dotProduct])
  let LF := (Module.finBasis K ((A → K) ⧸ prefixErrors W F)).equivFun
  let DF := (LF.toLinearMap.comp (prefixPrimitive M W F)).toMatrix'
  let TF := (LF.toLinearMap.comp (prefixClock clk W F)).toMatrix'
  have step := physicalPrefix_rational_matrix_transfer_restrict M tri clk W fc LF L
    U G penCol tr
  have penF : ∀ j, (fun i => UF i j)∈rationalPencilKernel TF DF 0 :=
    (rationalPencil_columns_iff_matrix TF DF 0 UF).mpr (by simpa only [map_zero,add_zero] using step.1)
  let v := fun i => UF i j
  have mem := rationalPencil_regular_constant_kernel TF DF v (fun i => regF i j) (penF j)
  have memPrim : (infinityResidue ∘ v)∈(prefixPrimitive M W F).ker := by
    apply LinearMap.mem_ker.mpr
    apply LF.injective
    rw [map_zero]
    exact (LinearMap.toMatrix'_mulVec (LF.toLinearMap.comp (prefixPrimitive M W F)) _).symm.trans
      (LinearMap.mem_ker.mp mem)
  have scale : (infinityResidue ∘ v)=l₀ j • wF := by
    funext i
    change infinityResidue (UF i j)=l₀ j*w i.val
    have eq := congrFun (const i) j
    change infinityResidue (UF i j)=w i.val*l₀ j at eq
    exact eq.trans (mul_comm _ _)
  rw [scale] at memPrim
  have ker := Submodule.smul_mem (prefixPrimitive M W F).ker (l₀ j)⁻¹ memPrim
  rw [smul_smul,inv_mul_cancel₀ j0,one_smul] at ker
  exact ⟨⟨ξ,z,eig,s0⟩,lift,ker⟩

end RKResearch.Certified.Graded.Chronological
