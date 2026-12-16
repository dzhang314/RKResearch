module

public import RKCert.ReviewedNative.Chronological.AnchoredChainSamples
public import RKCert.ReviewedNative.Chronological.AnchoredSupportedShortZeroImage
import RKCert.ReviewedNative.Chronological.SampledMinor
import Lean.Elab.Tactic.Omega

public section

/-! # The all-dead terminal allocation at grade eighteen -/

namespace RKResearch.Certified.Graded.Chronological

open Module Matrix Polynomial Reverse

set_option maxHeartbeats 4000000

/-- An actual seventeen-input bank with two errors cannot end its
central intervals in a fully paid two-row zero-clock block.
A nonzero-column determinant on the physical quotient replaces
the rational transfer, which has no moving dimension in this
case. The earlier paid ingress is essential. -/
theorem ResidualBand.anchored_third_gain_all_dead_terminal
    {K : Type*} [Field K] {a b p c : ℕ} (P : ResidualBand K 17 2)
    (anchor : P.x 0=0) (origin : ∀ w∈P.W, w 0=0)
    (units : ∀ k : ℕ, 0<k → k≤17 → (k:K)≠0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (a₀ : 0<a) (ab : a≤b) (bp : b≤p) (pc : p≤c) (last : c≤15)
    (wide : c=p+2) (zeroBlock : ∀ i : PhysicalInterval 18 p c, P.x i.val=0) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C₀ ⊓ annih P.W
    rowLevel T₀ Y 0 a=rowLevel T₀ Y 0 b → rowLevel T₀ Y 0 p=rowLevel T₀ Y 0 c →
    2≤rowIngress T₀ 0 a b → 2≤rowIngress T₀ 0 p c → False := by
  classical
  intro T₀ C₀ Y flat₁ flat₂ paid₁ paid₂
  let bc := bp.trans pc
  let ac := ab.trans bc
  let p₀ := a₀.trans_le (ab.trans bp)
  let c₀ := a₀.trans_le ac
  have tail : c≤17+1 := last.trans (by decide)
  let I := PhysicalPrefix 18 c
  let J := PhysicalInterval 18 p c
  let M := P.primitiveMatrix
  let W := prefixErrors P.W c
  let B := prefixPrimitive M P.W c
  let T := prefixClock P.x P.W c
  let x (i : I) := P.x i.val
  let y (i : J) := P.x i.val
  let f := physicalIntervalInclusion (n := 18) (c := c) p₀
  let E := extendColumn (K := K) f
  let B_J : Matrix J J K := M.submatrix Subtype.val Subtype.val
  have read := (P.weak_plateau_detection tri origin top a₀ ab (bc.trans tail)
    flat₁ paid₁ le_rfl (ac.trans tail)).2.2
  have see (w : Fin 18 → K) (hw : w∈P.W) (hide : ∀ i : Fin 18, i.val<a → w i=0) : w=0 := by
    apply read w hw
    intro v hv
    rw [row_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases ia : i.val<a
    · have vanished : M.mulVecLin w i=0 := by
        change ∑ j, P.B i j*w j=0
        exact Finset.sum_eq_zero fun j _ => by
          by_cases ja : j.val<a
          · rw [hide j ja,mul_zero]
          · rw [tri i j (ia.trans_le (Nat.le_of_not_gt ja)),zero_mul]
      rw [vanished,mul_zero]
    · rw [mem_rowPrefix.mp hv.1 i ia,zero_mul]
  have detect := P.prefixErrors_disjoint_restriction_of_head_read tri origin ac read
  have early := (P.anchored_supported_block_kernel tri origin top a₀ ab (bc.trans tail) flat₁ paid₁).2.2
  obtain ⟨ker,dimB,late⟩ := P.anchored_supported_block_kernel tri origin top p₀ pc tail flat₂ paid₂
  change B.ker=B_J.mulVecLin.ker.map E at ker
  change finrank K B.ker=2 at dimB
  have dead (z : I → K) (hz : z∈B.ker) : x*z=0 := by
    obtain ⟨u,_,rfl⟩ := ker ▸ hz
    have ze : y*u=0 := funext fun j => by
      change P.x j.val*u j=0
      rw [zeroBlock j,zero_mul]
    rw [show x*E u=E (y*u) from diagonalClock_extendColumn f x u,ze,map_zero]
  have included : B.ker≤T.ker := fun z hz => LinearMap.mem_ker.mpr (by
    change W.mkQ (x*z)=0
    rw [dead z hz,map_zero])
  have ontoT : Function.Surjective T :=
    P.prefix_clock_onto anchor origin (fun j => units _ (by omega) (by omega)) c
  have ontoB : Function.Surjective B :=
    (P.anchored_prefix_primitive_duality origin top tri c₀ tail).2.2
  have qdim : finrank K ((I → K) ⧸ W)+2=Fintype.card I := by
    have h := B.finrank_range_add_finrank_ker
    rw [dimB,LinearMap.range_eq_top.mpr ontoB,finrank_top,finrank_fintype_fun_eq_card] at h
    exact h
  have dimT : finrank K T.ker=2 := by
    have h := T.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr ontoT,finrank_top,finrank_fintype_fun_eq_card] at h
    exact Nat.add_left_cancel (h.trans qdim.symm)
  have equal : B.ker=T.ker := Submodule.eq_of_le_of_finrank_le included (dimT.trans dimB.symm).le
  let ρ : (Fin 18 → K) →ₗ[K] (I → K) := LinearMap.funLeft K K Subtype.val
  let q₀ (j : Fin 18) := ρ (P.powerColumn j)
  let q (j : ℕ) := if h : j≤17 then q₀ ⟨j,by omega⟩ else 0
  have qeq (j : ℕ) (hj : j≤17) : q j=q₀ ⟨j,by omega⟩ := by
    dsimp only [q]
    rw [dite_eq_left hj]
  obtain ⟨_,pos,advance,primitive⟩ := P.power_relations anchor origin units top
  have pr (j : Fin 18) (hj : 0<j.val) : T (q₀ j)=((j.val+1 : ℕ):K) • B (q₀ j) := by
    let Mt : Matrix I I K := M.submatrix Subtype.val Subtype.val
    have h := Submodule.mem_map_of_mem (f := ρ) (primitive j)
    have z := (Submodule.Quotient.mk_eq_zero W).mpr h
    change W.mkQ (ρ (((j.val+1:ℕ):K) • M.mulVecLin (P.powerColumn j)-P.x*P.powerColumn j))=0 at z
    have loc : ρ (M.mulVecLin (P.powerColumn j))=Mt.mulVecLin (q₀ j) :=
      P.anchored_prefix_primitive_local tri _ (pos _ (fun eq => (Nat.ne_of_gt hj) (congrArg Fin.val eq)))
    rw [map_sub,map_smul,loc,map_sub,map_smul,sub_eq_zero] at z
    exact z.symm
  have cl (j : Fin 17) : W.mkQ (q₀ j.succ)=T (q₀ j.castSucc) := by
    have h := (Submodule.Quotient.mk_eq_zero W).mpr (Submodule.mem_map_of_mem (f := ρ) (advance j))
    change W.mkQ (ρ (P.powerColumn j.succ-P.x*P.powerColumn j.castSucc))=0 at h
    rw [map_sub,map_sub,sub_eq_zero] at h
    exact h
  have prev (j : ℕ) (j₀ : 1<j) (jd : j≤17) (inside : q j∈B.ker) : q (j-1)∈B.ker := by
    let i : Fin 17 := ⟨j-1,by omega⟩
    have i₀ : 0 < i.val := by dsimp only [i]; omega
    have qi : q (j-1)=q₀ i.castSucc := by rw [qeq (j-1) (by omega)]; rfl
    have qj : q j=q₀ i.succ := by
      rw [qeq j jd]
      congr 1
      apply Fin.ext
      change j=j-1+1
      omega
    have step : T (q (j-1))=W.mkQ (q j) := by rw [qi,qj,cl]
    have pencil : T (q (j-1))=(j:K) • B (q (j-1)) := by
      rw [qi,pr i.castSucc i₀]
      change (((j-1+1:ℕ):K)) • B (q₀ i.castSucc)=(j:K) • B (q₀ i.castSucc)
      rw [Nat.sub_add_cancel (by omega : 1≤j)]
    have support : q j ∘ physicalPrefixInclusion bc=0 :=
      funext fun k => congrFun (late _ inside) (physicalPrefixInclusion bp k)
    have hz := (physicalPrefix_no_predecessor_of_supported_earlier M tri P.x P.W ab bc detect early
      (j:K) (units j (by omega) jd) (q (j-1)) (q j) support (dead _ inside) pencil step).1
    have kill : T (q (j-1))=0 := by rw [step,hz,map_zero]
    exact equal.symm ▸ LinearMap.mem_ker.mpr kill
  have live (j : ℕ) (lo : 3≤j) (hi : j≤17) : T (q j)≠0 := by
    intro hz
    have h₂ : q j∈B.ker := equal.symm ▸ LinearMap.mem_ker.mpr hz
    have h₁ := prev j (by omega) hi h₂
    have h₀ := prev (j-1) (by omega) (by omega) h₁
    apply P.power_no_three_physical_prefix anchor origin units top tri ac see (s := j-2) (by omega) (by omega)
    intro k i ia
    have ki : k.val≤2 := by have := k.isLt; omega
    have state : q (j-2+k.val)∈B.ker := by
      rcases (show k.val=0 ∨ k.val=1 ∨ k.val=2 by omega) with h|h|h
      · rw [h,add_zero,show j-2=j-1-1 by omega]
        exact h₀
      · rwa [h,show j-2+1=j-1 by omega]
      · rwa [h,show j-2+2=j by omega]
    have v : q (j-2+k.val) i=0 :=
      congrFun (late _ state) ⟨i.val,i.property.1,ia.trans_le (ab.trans bp)⟩
    rw [qeq (j-2+k.val) (by omega)] at v
    exact v
  let L := (Module.finBasis K ((I → K) ⧸ W)).equivFun
  let κ := Fin (finrank K ((I → K) ⧸ W))
  let D := L.toLinearMap.comp B
  let T' := L.toLinearMap.comp T
  obtain ⟨S,Sread⟩ := T'.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (L.surjective.comp ontoT))
  let F := (D.comp S).toMatrix'
  let A : Matrix κ κ K[X] := Matrix.of fun i j => C ((1 : Matrix κ κ K) i j)-X*C (F i j)
  have evalA (s : K) : A.map (evalRingHom s)=1-s • F := by
    ext i j
    change (C ((1 : Matrix κ κ K) i j)-X*C (F i j)).eval s=(1 : Matrix κ κ K) i j-s*F i j
    rw [eval_sub,eval_C,eval_mul,eval_X,eval_C]
  have evalDet (s : K) : A.det.eval s=(A.map (evalRingHom s)).det := (evalRingHom s).map_det A
  have detNZ : A.det≠0 := by
    intro z
    have e := evalDet (0:K)
    rw [z,eval_zero,evalA,zero_smul,sub_zero,Matrix.det_one] at e
    exact zero_ne_one e
  have degree (i j : κ) : (A i j).natDegree ≤ if i∈(Finset.univ : Finset κ) then 1 else 0 := by
    change (C ((1 : Matrix κ κ K) i j)-X*C (F i j)).natDegree≤_
    simp only [Finset.mem_univ,ite_true]
    refine (natDegree_sub_le_of_le (m := 1) (n := 1) ?_ ?_).trans_eq (max_self _)
    · rw [natDegree_C]
      exact Nat.zero_le _
    · exact natDegree_mul_le.trans (by rw [natDegree_X,natDegree_C,add_zero])
  have upper := affine_minor_degree_loss A Finset.univ degree detNZ
  have cardI : Fintype.card I=c-1 := physical_block_card c₀ tail
  have cardκ : Fintype.card κ + 2 = c-1 := by simpa only [κ,Fintype.card_fin,cardI] using qdim
  have root (j : ℕ) (j₀ : 3≤j) (jd : j≤16) : A.det.IsRoot ((j+1:ℕ):K) := by
    let s : K := ((j+1:ℕ):K)
    let u := q j
    let v := T' u
    have v₀ : v≠0 := fun z => live j j₀ (by omega) (L.injective (z.trans (map_zero L.toLinearMap).symm))
    have hT : T' (S v)=v := by
      have e := congrArg (fun F : (κ → K) →ₗ[K] (κ → K) => F v) Sread
      exact e
    have kill : T (u-S v)=0 := by
      apply L.injective
      change T' (u-S v)=L 0
      rw [map_sub,hT,sub_self,map_zero]
    have dz : B u=B (S v) := by
      have inB : u-S v∈B.ker := equal.symm ▸ LinearMap.mem_ker.mpr kill
      exact sub_eq_zero.mp (by simpa only [map_sub] using LinearMap.mem_ker.mp inB)
    have pr' : T u=s • B u := by
      change T (q j)=s • B (q j)
      rw [qeq j (by omega)]
      exact pr ⟨j,by omega⟩ (show 0<j by omega)
    have solve : (A.map (evalRingHom s)).mulVecLin v=0 := by
      change (A.map (evalRingHom s)) *ᵥ v=0
      rw [evalA,Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,← Matrix.mulVecLin_apply]
      change v-s • F.mulVecLin v=0
      have fd : F.mulVecLin v=L (B (S v)) := LinearMap.toMatrix'_mulVec _ v
      rw [fd,← dz,← map_smul,← pr']
      exact sub_self _
    change A.det.eval s=0
    rw [evalDet]
    by_contra nz
    have inj := Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr nz))
    exact v₀ (inj (solve.trans (Matrix.mulVec_zero _).symm))
  let samples := (Finset.Icc 3 16).image (fun j : ℕ => ((j+1:ℕ):K))
  have inject : Set.InjOn (fun j : ℕ => ((j+1:ℕ):K)) (Finset.Icc 3 16) := by
    intro i hi j hj eq
    have hi' := Finset.mem_Icc.mp hi
    have hj' := Finset.mem_Icc.mp hj
    have e : (i:K)=(j:K) := add_right_cancel (by simpa only [Nat.cast_add,Nat.cast_one] using eq :
      (i:K)+1=(j:K)+1)
    have contra (u v : ℕ) (uv : u<v) (bound : v≤16) (e : (u:K)=(v:K)) : False := by
      apply units (v-u) (by omega) (by omega)
      rw [Nat.cast_sub uv.le,e,sub_self]
    exact le_antisymm (le_of_not_gt (fun z => contra j i z hi'.2 e.symm))
      (le_of_not_gt (fun z => contra i j z hj'.2 e))
  have sampleCard : samples.card=14 := by
    change ((Finset.Icc 3 16).image (fun j : ℕ => ((j+1:ℕ):K))).card=14
    rw [Finset.card_image_of_injOn inject,Nat.card_Icc]
  have factors : (∏ a∈samples, (X-C a))∣A.det := by
    apply Finset.prod_dvd_of_coprime
    · intro a _ b _ neq
      exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr neq).isUnit
    · intro a ha
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
      exact dvd_iff_isRoot.mpr (root j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2)
  have lower := natDegree_le_of_dvd factors detNZ
  rw [natDegree_prod _ _ (fun a _ => X_sub_C_ne_zero a)] at lower
  simp only [natDegree_X_sub_C,Finset.sum_const,smul_eq_mul,mul_one,sampleCard] at lower
  rw [Finset.card_univ] at upper
  omega

end RKResearch.Certified.Graded.Chronological
