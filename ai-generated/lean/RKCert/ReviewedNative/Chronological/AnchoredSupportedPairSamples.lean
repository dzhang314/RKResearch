module

public import RKCert.ReviewedNative.Chronological.AnchoredChainSamples
public import RKCert.ReviewedNative.Chronological.AnchoredPrefixRestriction
public import RKCert.ReviewedNative.Chronological.AnchoredSupportedKernel
import RKCert.ReviewedNative.Chronological.AnchoredBlockColumns
import Lean.Elab.Tactic.Omega

public section

/-! # A live one-edge sample using the preceding supported interval

When only one shift is available, a zero guarded pair would hide
its first actual state in the final dead subspace. The previous
actual power then lies in the earlier primitive kernel, so all
three genuine columns vanish on the same detecting head. -/

namespace RKResearch.Certified.Graded.Chronological

open Module Polynomial Matrix Reverse

set_option maxHeartbeats 1500000

/-- A prescribed primitive preimage on the earlier block makes
the head of a nonzero-parameter predecessor vanish. The target
need not vanish through the whole earlier block. -/
theorem physicalPrefix_predecessor_head_of_primitive_preimage
    {K : Type*} [Field K] {n a b c : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (tri : ∀ i j, i.val<j.val → M i j=0)
    (clk : Fin n → K) (W : Submodule K (Fin n → K)) (ab : a≤b) (bc : b≤c)
    (early : ∀ w∈(prefixPrimitive M W b).ker, w ∘ physicalPrefixInclusion ab=0)
    (μ : K) (muNZ : μ≠0) (u z : PhysicalPrefix n c → K) (v : PhysicalPrefix n b → K)
    (supported : v ∘ physicalPrefixInclusion ab=0)
    (image : prefixPrimitive M W b v=(prefixErrors W b).mkQ (z ∘ physicalPrefixInclusion bc))
    (pencil : prefixClock clk W c u=μ • prefixPrimitive M W c u)
    (next : prefixClock clk W c u=(prefixErrors W c).mkQ z) :
    u ∘ physicalPrefixInclusion (ab.trans bc)=0 := by
  let R := prefixQuotientRestriction W bc
  let U := physicalPrefixRestriction (K := K) (n := n) bc
  have step : prefixClock clk W b (U u)=prefixPrimitive M W b v := by
    have e := congrArg R next
    rw [← LinearMap.comp_apply,show R.comp (prefixClock clk W c)=_ from prefixClock_restrict clk W bc,
      LinearMap.comp_apply,show R ((prefixErrors W c).mkQ z)=_ from prefixQuotientRestriction_mkQ W bc z] at e
    change prefixClock clk W b (U u)=(prefixErrors W b).mkQ (z ∘ physicalPrefixInclusion bc) at e
    rwa [← image] at e
  have rel : prefixClock clk W b (U u)=μ • prefixPrimitive M W b (U u) := by
    have e := congrArg R pencil
    rw [map_smul,← LinearMap.comp_apply,← LinearMap.comp_apply,
      show R.comp (prefixClock clk W c)=_ from prefixClock_restrict clk W bc,
      show R.comp (prefixPrimitive M W c)=_ from prefixPrimitive_restrict M tri W bc,
      LinearMap.comp_apply,LinearMap.comp_apply] at e
    exact e
  have killed : μ • U u-v∈(prefixPrimitive M W b).ker := by
    apply LinearMap.mem_ker.mpr
    rw [map_sub,map_smul,← rel,step,sub_self]
  have z₀ := early _ killed
  funext i
  have e : μ*u (physicalPrefixInclusion (ab.trans bc) i)-v (physicalPrefixInclusion ab i)=0 :=
    congrFun z₀ i
  have v₀ : v (physicalPrefixInclusion ab i)=0 := congrFun supported i
  rw [v₀,sub_zero] at e
  exact (mul_eq_zero.mp e).resolve_left muNZ

/-- One-shift samples are nonzero once the head of any predecessor
of the actual joint-kernel guard target must vanish. -/
theorem ResidualBand.actual_pair_sample_nullity_of_predecessor
    {K κ η : Type*} [Field K] {d g a c k : ℕ} (P : ResidualBand K d g)
    (anchor : P.x 0=0) (origin : ∀ w∈P.W, w 0=0)
    (units : ∀ u : ℕ, 0<u → u≤d → (u:K)≠0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0) (ac : a≤c)
    (visible : ∀ w∈P.W, (∀ i : Fin (d+1), i.val<a → w i=0) → w=0)
    (deadHead : ∀ z∈(prefixPrimitive P.primitiveMatrix P.W c).ker ⊓
        (prefixClock P.x P.W c).ker, z ∘ physicalPrefixInclusion ac=0)
    (predecessor : ∀ u z : PhysicalPrefix (d+1) c → K,
      z∈(prefixPrimitive P.primitiveMatrix P.W c).ker ⊓ (prefixClock P.x P.W c).ker →
      prefixClock P.x P.W c u=((k+1 : ℕ):K) • prefixPrimitive P.primitiveMatrix P.W c u →
      prefixClock P.x P.W c u=(prefixErrors P.W c).mkQ z →
      u ∘ physicalPrefixInclusion ac=0)
    (G : (PhysicalPrefix (d+1) c → K) →ₗ[K] (η → K))
    (L : ((PhysicalPrefix (d+1) c → K) ⧸ prefixErrors P.W c) →ₗ[K] (κ → K))
    (start : 0<k) (last : k+2≤d)
    (cover : G.ker ⊔ ((prefixPrimitive P.primitiveMatrix P.W c).ker ⊓
      (prefixClock P.x P.W c).ker)=⊤) :
    let A := shiftedChainPencil (t := 1) (L.comp (prefixErrors P.W c).mkQ)
      (L.comp (prefixClock P.x P.W c)) (L.comp (prefixPrimitive P.primitiveMatrix P.W c)) G
    1≤finrank K (A.map (evalRingHom (((k+2 : ℕ):K)))).mulVecLin.ker := by
  classical
  intro A
  let I i := PhysicalPrefix (d+1) i
  let ρ (i : ℕ) : (Fin (d+1) → K) →ₗ[K] (I i → K) := LinearMap.funLeft K K Subtype.val
  let q (i : ℕ) (j : Fin (d+1)) := ρ i (P.powerColumn j)
  let Q (i : ℕ) := (prefixErrors P.W i).mkQ
  let X (i : ℕ) := prefixClock P.x P.W i
  let B (i : ℕ) := prefixPrimitive P.primitiveMatrix P.W i
  let j₀ : Fin (d+1) := ⟨k,by omega⟩
  let j₁ : Fin (d+1) := ⟨k+1,by omega⟩
  let j₂ : Fin (d+1) := ⟨k+2,by omega⟩
  obtain ⟨_,pos,step,prim⟩ := P.power_relations anchor origin units top
  have nzero (j : Fin (d+1)) (hj : 0<j.val) : j≠0 := fun eq =>
    (Nat.ne_of_gt hj) (congrArg Fin.val eq)
  have pr (i : ℕ) (j : Fin (d+1)) (hj : 0<j.val) :
      X i (q i j) = ((j.val+1 : ℕ):K) • B i (q i j) := by
    let M : Matrix (I i) (I i) K := P.primitiveMatrix.submatrix Subtype.val Subtype.val
    have h := Submodule.mem_map_of_mem (f := ρ i) (prim j)
    have z := (Submodule.Quotient.mk_eq_zero (prefixErrors P.W i)).mpr h
    change Q i (ρ i (((j.val+1:ℕ):K) • P.primitiveMatrix.mulVecLin
      (P.powerColumn j) - P.x*P.powerColumn j))=0 at z
    have loc : ρ i (P.primitiveMatrix.mulVecLin (P.powerColumn j)) = M.mulVecLin (q i j) :=
      P.anchored_prefix_primitive_local tri _ (pos _ (nzero j hj))
    rw [map_sub,map_smul,loc,map_sub,map_smul,sub_eq_zero] at z
    exact z.symm
  have cl (i : ℕ) (j : Fin d) : Q i (q i j.succ)=X i (q i j.castSucc) := by
    have h := (Submodule.Quotient.mk_eq_zero (prefixErrors P.W i)).mpr
      (Submodule.mem_map_of_mem (f := ρ i) (step j))
    change Q i (ρ i (P.powerColumn j.succ-P.x*P.powerColumn j.castSucc))=0 at h
    rw [map_sub,map_sub,sub_eq_zero] at h
    exact h
  have c₁₂ : Q c (q c j₂)=X c (q c j₁) := cl c ⟨k+1,by omega⟩
  have c₀₁ : Q c (q c j₁)=X c (q c j₀) := cl c ⟨k,by omega⟩
  obtain ⟨u,hu,z,hz,split⟩ := Submodule.mem_sup.mp
    (cover.ge (Submodule.mem_top (x := q c j₁)))
  have xSame : X c u=X c (q c j₁) := by
    rw [← split,map_add,LinearMap.mem_ker.mp hz.2,add_zero]
  have bSame : B c u=B c (q c j₁) := by
    rw [← split,map_add,LinearMap.mem_ker.mp hz.1,add_zero]
  let r : Fin 2 → I c → K := Fin.cases u (fun _ => q c j₂)
  have nz : r≠0 := by
    intro zero
    have uz : u=0 := congrFun zero 0
    have q₂ : q c j₂=0 := congrFun zero 1
    have q₁ : z=q c j₁ := by rwa [uz,zero_add] at split
    have on₀ : q a j₀=0 := predecessor (q c j₀) z hz (pr c j₀ start) (by
      change X c (q c j₀)=Q c z
      rw [q₁,c₀₁])
    have on₁ : q a j₁=0 := by
      change q c j₁ ∘ physicalPrefixInclusion ac=0
      rw [← q₁]
      exact deadHead z hz
    have on₂ : q a j₂=0 := funext fun i => congrFun q₂ (physicalPrefixInclusion ac i)
    apply P.power_no_three anchor origin units top tri a visible last
    intro i ia
    by_cases iz : i=0
    · subst i
      exact ⟨pos _ (nzero j₀ start),pos _ (nzero j₁ (Nat.succ_pos _)),
        pos _ (nzero j₂ (Nat.succ_pos _))⟩
    · let i' : I a := ⟨i,Nat.pos_of_ne_zero (fun e => iz (Fin.ext e)),ia⟩
      exact ⟨congrFun on₀ i',congrFun on₁ i',congrFun on₂ i'⟩
  have prr (i : Fin 2) : X c (r i)=(((k+2 : ℕ):K)+(i.val:K)) • B c (r i) := by
    fin_cases i
    · change X c u=(((k+2 : ℕ):K)+((0:ℕ):K)) • B c u
      rw [Nat.cast_zero,add_zero,xSame,bSame]
      exact pr c j₁ (Nat.succ_pos _)
    · change X c (q c j₂)=(((k+2 : ℕ):K)+((1:ℕ):K)) • B c (q c j₂)
      rw [← Nat.cast_add]
      exact pr c j₂ (Nat.succ_pos _)
  have tr : chainShiftRows (L.comp (Q c)) (L.comp (X c)) 1 r=0 := by
    funext i z
    fin_cases i
    change L (Q c (q c j₂)) z-L (X c u) z=0
    rw [c₁₂,xSame,sub_self]
  have mem : (fun j : Fin 2 × I c => r j.1 j.2)∈
      (A.map (evalRingHom (((k+2 : ℕ):K)))).mulVecLin.ker := by
    apply (shiftedChainPencil_sample_iff (L.comp (Q c)) (L.comp (X c)) (L.comp (B c)) G _ r).mpr
    refine ⟨fun i => ?_,tr,LinearMap.mem_ker.mp hu⟩
    change L (X c (r i))= _ • L (B c (r i))
    rw [prr,map_smul]
  apply Nat.pos_of_ne_zero
  intro h
  rw [Submodule.finrank_eq_zero.mp h,Submodule.mem_bot] at mem
  exact nz (funext fun i => funext fun j => congrFun mem (i,j))

/-- One-shift samples are nonzero at actual starts with a paid
predecessor, using the support of the earlier and terminal
primitive kernels. The head row guards only the first state. -/
theorem ResidualBand.actual_supported_pair_sample_nullity
    {K κ η : Type*} [Field K] {d g a b c k : ℕ} (P : ResidualBand K d g)
    (anchor : P.x 0=0) (origin : ∀ w∈P.W, w 0=0)
    (units : ∀ u : ℕ, 0<u → u≤d → (u:K)≠0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0) (ab : a≤b) (bc : b≤c)
    (visible : ∀ w∈P.W, (∀ i : Fin (d+1), i.val<a → w i=0) → w=0)
    (early : ∀ v∈(prefixPrimitive P.primitiveMatrix P.W b).ker,
      v ∘ physicalPrefixInclusion ab=0)
    (endSupport : ∀ v∈(prefixPrimitive P.primitiveMatrix P.W c).ker,
      v ∘ physicalPrefixInclusion bc=0)
    (G : (PhysicalPrefix (d+1) c → K) →ₗ[K] (η → K))
    (L : ((PhysicalPrefix (d+1) c → K) ⧸ prefixErrors P.W c) →ₗ[K] (κ → K))
    (start : 0<k) (last : k+2≤d)
    (cover : G.ker ⊔ ((prefixPrimitive P.primitiveMatrix P.W c).ker ⊓
      (prefixClock P.x P.W c).ker)=⊤) :
    let A := shiftedChainPencil (t := 1) (L.comp (prefixErrors P.W c).mkQ)
      (L.comp (prefixClock P.x P.W c)) (L.comp (prefixPrimitive P.primitiveMatrix P.W c)) G
    1≤finrank K (A.map (evalRingHom (((k+2 : ℕ):K)))).mulVecLin.ker := by
  have head (z : PhysicalPrefix (d+1) c → K)
      (hz : z∈(prefixPrimitive P.primitiveMatrix P.W c).ker ⊓ (prefixClock P.x P.W c).ker) :
      z ∘ physicalPrefixInclusion (ab.trans bc)=0 :=
    funext fun i => congrFun (endSupport z hz.1) (physicalPrefixInclusion ab i)
  apply P.actual_pair_sample_nullity_of_predecessor anchor origin units top tri (ab.trans bc) visible head
    _ G L start last cover
  intro u z hz pen step
  refine physicalPrefix_predecessor_head_of_primitive_preimage P.primitiveMatrix tri P.x P.W ab bc
    early ((k+1:ℕ):K) (units _ (by omega) (by omega)) u z 0 rfl ?_ pen step
  rw [endSupport z hz.1,map_zero,map_zero]


/-- With a literal full earlier block, an actual one-shift sample
remains nonzero even if the guarded target has nonzero entries
on that block. An earlier primitive preimage replaces the full
support assumption on the terminal kernel. -/
theorem ResidualBand.actual_pair_sample_of_full_first
    {K κ η : Type*} [Field K] {d g a b c k : ℕ} (P : ResidualBand K d g)
    (anchor : P.x 0=0) (origin : ∀ w∈P.W, w 0=0)
    (units : ∀ u : ℕ, 0<u → u≤d → (u:K)≠0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (a₀ : 0<a) (ab : a≤b) (bc : b≤c) (last : c≤d+1)
    (wide : b=a+2*g)
    (visible : ∀ w∈P.W, (∀ i : Fin (d+1), i.val<a → w i=0) → w=0)
    (G : (PhysicalPrefix (d+1) c → K) →ₗ[K] (η → K))
    (L : ((PhysicalPrefix (d+1) c → K) ⧸ prefixErrors P.W c) →ₗ[K] (κ → K))
    (start : 0<k) (endCol : k+2≤d)
    (cover : G.ker ⊔ ((prefixPrimitive P.primitiveMatrix P.W c).ker ⊓
      (prefixClock P.x P.W c).ker)=⊤) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C₀ ⊓ annih P.W
    rowLevel T₀ Y 0 a=rowLevel T₀ Y 0 b → g≤rowIngress T₀ 0 a b →
    let A := shiftedChainPencil (t := 1) (L.comp (prefixErrors P.W c).mkQ)
      (L.comp (prefixClock P.x P.W c)) (L.comp (prefixPrimitive P.primitiveMatrix P.W c)) G
    1≤finrank K (A.map (evalRingHom (((k+2 : ℕ):K)))).mulVecLin.ker := by
  classical
  intro T₀ C₀ Y flat paid A
  let M := P.primitiveMatrix
  let J := PhysicalInterval (d+1) a b
  let B : (J → K) →ₗ[K] (J → K) := (M.submatrix Subtype.val Subtype.val).mulVecLin
  let f := physicalIntervalInclusion (n := d+1) (c := b) a₀
  let E := extendColumn (K := K) f
  let U := physicalPrefixRestriction (K := K) (n := d+1) bc
  have triM (i j : Fin (d+1)) (eq : i.val<j.val) : M i j=0 := tri i j eq
  have flag := P.anchored_rows (e := 0) tri origin top
  have paidAt {i : ℕ} (ai : a ≤ i) (bound : i≤d+1) : rowKappa T₀ C₀ 0 i+g+1=i :=
    (P.weak_plateau_detection tri origin top a₀ ab (bc.trans last) flat paid ai bound).2.1
  have ra := paidAt le_rfl ((ab.trans bc).trans last)
  have rb := paidAt ab (bc.trans last)
  have dense : rowKappa T₀ C₀ 0 b=rowKappa T₀ C₀ 0 a+2*g := by omega
  have block : B.ker=LinearMap.range B :=
    (full_block_columns _ (fun j : J => P.x j.val)
      (AnchoredRows.full_block P.x T₀ M flag triM a₀ ab (bc.trans last) flat wide dense)).1
  obtain ⟨ker,_,early⟩ := P.anchored_supported_block_kernel tri origin top a₀ ab (bc.trans last) flat paid
  change (prefixPrimitive M P.W b).ker=B.ker.map E at ker
  have keep (z : PhysicalPrefix (d+1) c → K) (h : z∈(prefixPrimitive M P.W c).ker) :
      U z∈(prefixPrimitive M P.W b).ker := by
    apply LinearMap.mem_ker.mpr
    have e := congrArg (fun F : (PhysicalPrefix (d+1) c → K) →ₗ[K] _ => F z)
      (prefixPrimitive_restrict M triM P.W bc)
    change prefixQuotientRestriction P.W bc (prefixPrimitive M P.W c z)=prefixPrimitive M P.W b (U z) at e
    rwa [LinearMap.mem_ker.mp h,map_zero,eq_comm] at e
  refine P.actual_pair_sample_nullity_of_predecessor anchor origin units top tri (ab.trans bc) visible
    (fun z hz => early (U z) (keep z hz.1)) ?_ G L start endCol cover
  intro u z hz pencil next
  obtain ⟨r,hr,er⟩ := ker ▸ keep z hz.1
  obtain ⟨w,ew⟩ := block ▸ hr
  have head : E w ∘ physicalPrefixInclusion ab=0 := by
    funext i
    change Function.extend f w 0 (physicalPrefixInclusion ab i)=0
    apply Function.extend_apply' _ _ _
    rintro ⟨j,eq⟩
    have v := congrArg (fun i : PhysicalPrefix (d+1) b => i.val.val) eq
    exact (Nat.not_lt.mpr j.property.1) (v.symm ▸ i.property.2)
  refine physicalPrefix_predecessor_head_of_primitive_preimage M triM P.x P.W ab bc early ((k+1:ℕ):K)
    (units _ (by omega) (by omega)) u z (E w) head ?_ pencil next
  change (prefixErrors P.W b).mkQ ((M.submatrix (Subtype.val : PhysicalPrefix (d+1) b → Fin (d+1)) Subtype.val).mulVecLin (E w)) =
    (prefixErrors P.W b).mkQ (U z)
  rw [show _=E (B w) from physicalInterval_mulVecLin_extend M triM ab a₀ w,ew,er]

end RKResearch.Certified.Graded.Chronological
