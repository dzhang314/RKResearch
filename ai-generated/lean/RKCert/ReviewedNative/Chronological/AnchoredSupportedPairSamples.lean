module

public import RKCert.ReviewedNative.Chronological.AnchoredChainSamples
public import RKCert.ReviewedNative.Chronological.AnchoredPrefixRestriction
import Lean.Elab.Tactic.Omega

public section

/-! # A live one-edge sample using the preceding supported interval

When only one shift is available, a zero guarded pair would hide
its first actual state in the final dead subspace. The previous
actual power then lies in the earlier primitive kernel, so all
three genuine columns vanish on the same detecting head. -/

namespace RKResearch.Certified.Graded.Chronological

open Module Polynomial

set_option maxHeartbeats 1500000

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
  have c₀₁ : Q b (q b j₁)=X b (q b j₀) := cl b ⟨k,by omega⟩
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
    have q₁b : q b j₁=0 := by
      have h := endSupport z hz.1
      rwa [q₁] at h
    have clock₀ : X b (q b j₀)=0 := by rw [← c₀₁,q₁b,map_zero]
    have pr₀ := pr b j₀ (by exact start)
    rw [clock₀] at pr₀
    have cast : (((j₀.val+1 : ℕ):K))≠0 := units _ (by omega) (by dsimp [j₀]; omega)
    have kill₀ : q b j₀∈(B b).ker :=
      LinearMap.mem_ker.mpr ((smul_eq_zero.mp pr₀.symm).resolve_left cast)
    have on₀ : q a j₀=0 := early _ kill₀
    have on₁ : q a j₁=0 := funext fun i => congrFun q₁b (physicalPrefixInclusion ab i)
    have on₂ : q a j₂=0 := funext fun i => congrFun q₂ (physicalPrefixInclusion (ab.trans bc) i)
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

end RKResearch.Certified.Graded.Chronological
