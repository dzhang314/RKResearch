module

public import RKCert.ReviewedNative.Chronological.AnchoredSupportedClockKernel
public import RKCert.ReviewedNative.Chronological.AnchoredSupportedPairSamples
public import RKCert.ReviewedNative.Chronological.RationalSampledTransfer
public import RKCert.ReviewedNative.Chronological.AnchoredChainEndpoints
public import RKCert.ReviewedNative.Chronological.AnchoredGenericPencilRank
import Mathlib.LinearAlgebra.Projection
import Lean.Elab.Tactic.Omega

public section

/-! # A paid rational transfer between actual supported intervals -/

namespace RKResearch.Certified.Graded.Chronological

open Module Polynomial Matrix Reverse

private theorem support_complement_count {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] {S H V : Submodule K E} (hs : H≤S) (split : IsCompl V H) :
    finrank K (S⊓V : Submodule K E)+finrank K H = finrank K S := by
  have cover : (S⊓V) ⊔ H=S := by
    apply le_antisymm (sup_le inf_le_left hs)
    intro u hu
    obtain ⟨v,hv,z,hz,rfl⟩ := Submodule.mem_sup.mp (split.sup_eq_top.ge (Submodule.mem_top : u∈⊤))
    exact Submodule.mem_sup.mpr ⟨v,⟨(S.add_mem_iff_left (hs hz)).mp hu,hv⟩,z,hz,rfl⟩
  have apart : (S⊓V) ⊓ H=⊥ := (split.disjoint.mono_left inf_le_right).eq_bot
  have size := (S⊓V : Submodule K E).finrank_sup_add_finrank_inf_eq H
  rw [cover,apart,finrank_bot,add_zero] at size
  exact size.symm

private theorem supported_sample_set {K : Type*} [Field K] [DecidableEq K] {d t : ℕ}
    (units : ∀ j : ℕ, 0<j → j≤d → (j:K)≠0) (t₀ : 0<t) :
    let a := if t=1 then 2 else 1
    let S := (Finset.Icc a (d-t)).image (fun j : ℕ => ((j+1 : ℕ):K))
    0∉S ∧ S.card=d-t+1-a := by
  classical
  intro a S
  have apos : 0<a := by dsimp [a]; split <;> decide
  have top (j) (hj : j∈Finset.Icc a (d-t)) : j+1≤d := by
    have x := Finset.mem_Icc.mp hj
    omega
  have castDistinct (i j : ℕ) (ij : i<j) (jb : j+1≤d)
      (eq : ((i+1 : ℕ):K)=((j+1 : ℕ):K)) : False := by
    have cEq : (i:K)=(j:K) := add_right_cancel (by simpa only [Nat.cast_add,Nat.cast_one] using eq :
      (i:K)+1=(j:K)+1)
    apply units (j-i) (by omega) (by omega)
    rw [Nat.cast_sub ij.le,cEq,sub_self]
  have inj : Set.InjOn (fun j : ℕ => ((j+1 : ℕ):K)) (Finset.Icc a (d-t)) := by
    intro i hi j hj eq
    exact le_antisymm (le_of_not_gt fun e => castDistinct j i e (top i hi) eq.symm)
      (le_of_not_gt fun e => castDistinct i j e (top j hj) eq)
  refine ⟨?_,?_⟩
  · rintro hz
    obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp hz
    exact units _ (Nat.succ_pos _) (top j hj) eq
  · change (Finset.image _ _).card=_
    rw [Finset.card_image_of_injOn inj,Nat.card_Icc]

set_option maxHeartbeats 3000000

/-- A clock-invariant subspace of the actual primitive kernel
pays the leading nullity less its codimension. The zero charge
and physical quotient dimension use the entire primitive kernel. -/
theorem ResidualBand.anchored_guarded_endpoint_charges_of_clock_subspace
    {K κ η : Type*} [Field K] [Fintype κ] [DecidableEq κ] [DecidableEq η]
    {d g c loss : ℕ} (P : ResidualBand K d g)
    (anchor : P.x 0=0) (origin : ∀ w∈P.W, w 0=0)
    (units : ∀ k : ℕ, 0<k → k≤d → (k:K)≠0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0) (c₀ : 0<c) (last : c≤d+1)
    (G : (PhysicalPrefix (d+1) c → K) →ₗ[K] (η → K))
    (L : ((PhysicalPrefix (d+1) c → K) ⧸ prefixErrors P.W c) ≃ₗ[K] (κ → K)) :
    let I := PhysicalPrefix (d+1) c
    let W := prefixErrors P.W c
    let D := prefixPrimitive P.primitiveMatrix P.W c
    let T := prefixClock P.x P.W c
    let H := D.ker ⊓ T.ker
    let t := g-finrank K H
    finrank K D.ker=g →
    ∀ S : Submodule K (I → K), S≤D.ker →
      (∀ v∈S, (fun i : I => P.x i.val)*v∈S) → g≤finrank K S+loss →
    IsCompl G.ker H →
    let A := shiftedChainPencil (t := t) (L.toLinearMap.comp W.mkQ)
      (L.toLinearMap.comp T) (L.toLinearMap.comp D) G
    Fintype.card κ+g=Fintype.card I ∧
      t≤finrank K (A.map (evalRingHom (0:K))).mulVecLin.ker ∧
      t-loss≤finrank K (affineLeading A shiftedChainVariableRows).mulVecLin.ker := by
  classical
  intro I W D T H t dimD S incl stable cash split A
  let Q := L.toLinearMap.comp W.mkQ
  let B := L.toLinearMap.comp D
  let C := L.toLinearMap.comp T
  let X : Module.End K (I → K) := LinearMap.mulLeft K (fun i => P.x i.val)
  have ontoT : Function.Surjective T :=
    P.prefix_clock_onto anchor origin (fun j => units _ (by omega) (by omega)) c
  have ontoD : Function.Surjective D :=
    (P.anchored_prefix_primitive_duality origin top tri c₀ last).2.2
  have noK : L.toLinearMap.ker=⊥ := LinearMap.ker_eq_bot.mpr L.injective
  have dKer : B.ker=D.ker := LinearMap.ker_comp_of_ker_eq_bot _ noK
  have tKer : C.ker=T.ker := LinearMap.ker_comp_of_ker_eq_bot _ noK
  have dimT : finrank K T.ker=g := by
    have pa := T.finrank_range_add_finrank_ker
    have pb := D.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr ontoT,finrank_top] at pa
    rw [LinearMap.range_eq_top.mpr ontoD,finrank_top] at pb
    exact (Nat.add_left_cancel (pa.trans pb.symm)).trans dimD
  have quotient : Fintype.card κ+g=Fintype.card I := by
    have p := D.finrank_range_add_finrank_ker
    have chart := L.finrank_eq.trans (finrank_fintype_fun_eq_card _)
    rw [LinearMap.range_eq_top.mpr ontoD,finrank_top,dimD,chart,finrank_fintype_fun_eq_card] at p
    exact p
  have ht : finrank K H+t=g :=
    Nat.add_sub_of_le ((Submodule.finrank_mono (inf_le_left : H≤D.ker)).trans_eq dimD)
  refine ⟨quotient,?_,?_⟩
  · have witness := shiftedChainPencil_zero_nullity (t := t) Q C B G
    rw [tKer] at witness
    have s := support_complement_count (S := T.ker) (V := G.ker) (H := H) inf_le_right split
    rw [dimT] at s
    have eq : finrank K (T.ker ⊓ G.ker : Submodule K (I → K))=t :=
      Nat.add_right_cancel (s.trans (ht.symm.trans (Nat.add_comm _ _)))
    exact eq.symm.le.trans witness
  · have witness := shiftedChainPencil_infinity_nullity (t := t) Q C B G X rfl S (incl.trans dKer.ge) stable
    have full := G.ker.finrank_sup_add_finrank_inf_eq H
    rw [split.sup_eq_top,split.disjoint.eq_bot,finrank_top,finrank_bot,add_zero] at full
    change finrank K (I → K)=finrank K G.ker+finrank K H at full
    have cap := Submodule.finrank_le (S ⊔ G.ker : Submodule K (I → K))
    have r := S.finrank_sup_add_finrank_inf_eq G.ker
    have mid : finrank K S≤finrank K H+finrank K (S⊓G.ker : Submodule K (I → K)) := by
      apply Nat.le_of_add_le_add_right (b := finrank K G.ker)
      calc
        _ = finrank K (S ⊔ G.ker : Submodule K (I → K))+finrank K (S⊓G.ker : Submodule K (I → K)) := r.symm
        _ ≤ finrank K (I → K)+finrank K (S⊓G.ker : Submodule K (I → K)) := Nat.add_le_add_right cap _
        _ = _ := by rw [full]; ac_rfl
    have bound : t-loss≤finrank K (S⊓G.ker : Submodule K (I → K)) := by
      change g-finrank K H-loss≤finrank K (S⊓G.ker : Submodule K (I → K))
      rw [Nat.sub_sub]
      apply Nat.sub_le_iff_le_add.mpr
      calc
        g ≤ finrank K S+loss := cash
        _ ≤ (finrank K H+finrank K (S⊓G.ker : Submodule K (I → K)))+loss := Nat.add_le_add_right mid _
        _ = _ := by ac_rfl
    exact bound.trans witness

/-- The supported final block pays both endpoint losses and the
quotient dimension for its actual shifted pencil, for every
surjective terminal chart and complementary initial guard. -/
theorem ResidualBand.anchored_supported_guarded_endpoint_charges
    {K κ η : Type*} [Field K] [Fintype κ] [DecidableEq κ] [DecidableEq η]
    {d g p c : ℕ} (P : ResidualBand K d g)
    (anchor : P.x 0=0) (origin : ∀ w∈P.W, w 0=0)
    (units : ∀ k : ℕ, 0<k → k≤d → (k:K)≠0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0) (p₀ : 0<p) (pc : p≤c) (last : c≤d+1)
    (G : (PhysicalPrefix (d+1) c → K) →ₗ[K] (η → K))
    (L : ((PhysicalPrefix (d+1) c → K) ⧸ prefixErrors P.W c) ≃ₗ[K] (κ → K)) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C₀ ⊓ annih P.W
    rowLevel T₀ Y 0 p=rowLevel T₀ Y 0 c → g≤rowIngress T₀ 0 p c →
    let I := PhysicalPrefix (d+1) c
    let W := prefixErrors P.W c
    let D := prefixPrimitive P.primitiveMatrix P.W c
    let T := prefixClock P.x P.W c
    let H := D.ker ⊓ T.ker
    let t := g-finrank K H
    IsCompl G.ker H →
    let A := shiftedChainPencil (t := t) (L.toLinearMap.comp W.mkQ)
      (L.toLinearMap.comp T) (L.toLinearMap.comp D) G
    Fintype.card κ+g=Fintype.card I ∧
      t≤finrank K (A.map (evalRingHom (0:K))).mulVecLin.ker ∧
      t≤finrank K (affineLeading A shiftedChainVariableRows).mulVecLin.ker := by
  intro T₀ C₀ Y flat paid I W D T H t split
  have dimD : finrank K D.ker=g :=
    (P.anchored_supported_block_kernel tri origin top p₀ pc last flat paid).2.1
  have stable := (P.anchored_supported_terminal_clock_kernel tri origin top anchor units p₀ pc last flat paid).1
  simpa only [add_zero,Nat.sub_zero] using
    P.anchored_guarded_endpoint_charges_of_clock_subspace (loss := 0) anchor origin units top tri
      (p₀.trans_le pc) last G L dimD D.ker le_rfl stable (by rw [dimD,add_zero]) split

private theorem ResidualBand.anchored_matrix_transfer_with_final_basis_of_width_charge
    {K : Type*} [Field K] {d g a c loss : ℕ} (P : ResidualBand K d g)
    (anchor : P.x 0=0) (origin : ∀ w∈P.W, w 0=0)
    (units : ∀ k : ℕ, 0<k → k≤d → (k:K)≠0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 2≤g) (a₀ : 0<a) (ac : a≤c) (last : c≤d+1)
    (width : c-1+g*g+loss≤d+2) (tight : 3≤g ∨ c-1+g*g+loss≤d+1)
    (read : ∀ w∈P.W, (∀ v∈rowPrefix K (d+1) a ⊓ annih P.primitiveSpace,
      row v (P.primitiveMatrix.mulVecLin w)=0) → w=0) :
    let I := PhysicalPrefix (d+1) c
    let W := prefixErrors P.W c
    let L := (Module.finBasis K ((I → K) ⧸ W)).equivFun
    let Q := (L.toLinearMap.comp W.mkQ).toMatrix'
    let D := (L.toLinearMap.comp (prefixPrimitive P.primitiveMatrix P.W c)).toMatrix'
    let T := (L.toLinearMap.comp (prefixClock P.x P.W c)).toMatrix'
    let H := (prefixPrimitive P.primitiveMatrix P.W c).ker ⊓ (prefixClock P.x P.W c).ker
    let h := finrank K H
    let t := g-h
    let Db := prefixPrimitive P.primitiveMatrix P.W c
    let Tb := prefixClock P.x P.W c
    finrank K Db.ker=g →
    ∀ S : Submodule K (I → K), S≤Db.ker → (∀ v∈S, (fun i : I => P.x i.val)*v∈S) →
      g≤finrank K S+loss →
    h<g → Disjoint Db.ker W → Disjoint (Db.ker.map Tb) (H.map W.mkQ) →
    (∀ z∈H, ∀ i : I, i.val.val<a → z i=0) →
    ((∀ w∈P.W, (∀ i : Fin (d+1), i.val<a → w i=0) → w=0) →
     ∀ (J : (I → K) →ₗ[K] (Fin h → K)) (k : ℕ), 0<k → k+2≤d → J.ker ⊔ H=⊤ →
      let M := shiftedChainPencil (t := 1) (L.toLinearMap.comp W.mkQ)
        (L.toLinearMap.comp Tb) (L.toLinearMap.comp Db) J
      1≤finrank K (M.map (evalRingHom (((k+2 : ℕ):K)))).mulVecLin.ker) →
    ∃ J : (I → K) →ₗ[K] (Fin h → K), Function.Surjective J ∧ IsCompl J.ker H ∧
      ∃ (r : ℕ) (U : Matrix I (Fin r) (RatFunc K)) (G : Matrix (Fin r) (Fin r) (RatFunc K)),
        0<r ∧ Function.Injective U.mulVecLin ∧ IsUnit G ∧
        Disjoint ((rationalRead D).ker ⊓ (rationalRead T).ker) (LinearMap.range U.mulVecLin) ∧
        (∀ j, (fun i => U i j) ∈ rationalPencilKernel T D 0) ∧
        (Q.map (algebraMap K (RatFunc K)) * U.map (parameterShift (1:K)) * G =
          T.map (algebraMap K (RatFunc K)) * U) ∧
        ∃ V : Matrix (Fin (t+1) × I) (Fin r) (RatFunc K),
          let A := shiftedChainPencil (t := t) (L.toLinearMap.comp W.mkQ)
            (L.toLinearMap.comp (prefixClock P.x P.W c))
            (L.toLinearMap.comp (prefixPrimitive P.primitiveMatrix P.W c)) J
          LinearMap.range V.mulVecLin = (A.map (algebraMap K[X] (RatFunc K))).mulVecLin.ker ∧
          V.submatrix (fun i => (Fin.last t,i)) id = U.map (parameterShift (t:K)) := by
  classical
  intro I W L Qm Dm Tm H h t B A dimC Stable good stay enough hlt vis noPred hidden pair
  have t₀ : 0<t := by dsimp only [t]; omega
  have ht : h+t=g := by dsimp only [t]; omega
  have visible (w : Fin (d+1) → K) (hw : w∈P.W)
      (hide : ∀ i : Fin (d+1), i.val<a → w i=0) : w=0 := by
    apply read w hw
    intro v hv
    rw [row_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases ia : i.val < a
    · have vanish : P.primitiveMatrix.mulVecLin w i=0 := by
        change ∑ j, P.B i j*w j=0
        exact Finset.sum_eq_zero fun j _ => by
          by_cases ja : j.val < a
          · rw [hide j ja,mul_zero]
          · rw [tri i j (ia.trans_le (Nat.le_of_not_gt ja)),zero_mul]
      rw [vanish,mul_zero]
    · rw [mem_rowPrefix.mp hv.1 i ia,zero_mul]
  obtain ⟨V,comp⟩ := H.exists_isCompl
  let Jg := (Module.finBasis K H).equivFun
  let G := Jg.toLinearMap.comp (H.projectionOnto V comp)
  have ontoG : Function.Surjective G := Jg.surjective.comp (Submodule.projectionOnto_surjective comp)
  have gKer : G.ker=V := by
    rw [show G=Jg.toLinearMap.comp (H.projectionOnto V comp) from rfl,
      LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr Jg.injective),Submodule.ker_projectionOnto]
  have split : IsCompl G.ker H := by rw [gKer]; exact comp.symm
  let Q := L.toLinearMap.comp W.mkQ
  let T := L.toLinearMap.comp A
  let D := L.toLinearMap.comp B
  have ontoQ : Function.Surjective Q := L.surjective.comp W.mkQ_surjective
  have noK : L.toLinearMap.ker=⊥ := LinearMap.ker_eq_bot.mpr L.injective
  have dKer : D.ker=B.ker := LinearMap.ker_comp_of_ker_eq_bot _ noK
  have tKer : T.ker=A.ker := LinearMap.ker_comp_of_ker_eq_bot _ noK
  have qKer : Q.ker=W := by
    rw [show Q=L.toLinearMap.comp W.mkQ from rfl,LinearMap.ker_comp_of_ker_eq_bot _ noK,
      Submodule.ker_mkQ]
  have hEq : (D.ker ⊓ T.ker : Submodule K (I → K))=H := by rw [dKer,tKer]
  let Pen := shiftedChainPencil (t := t) Q T D G
  let R := shiftedChainVariableRows
    (t := t) (κ := Fin (finrank K ((I → K) ⧸ W))) (η := Fin h)
  obtain ⟨cardQ,zero,infi⟩ :=
    P.anchored_guarded_endpoint_charges_of_clock_subspace (loss := loss) anchor origin units top tri
      (a₀.trans_le ac) last G L dimC Stable good stay enough split
  let lo := if t=1 then 2 else 1
  let S := (Finset.Icc lo (d-t)).image (fun j : ℕ => ((j+1 : ℕ):K))
  obtain ⟨noZero,count⟩ := supported_sample_set units t₀
  change 0∉S at noZero
  change S.card=d-t+1-lo at count
  have sample (z : K) (hz : z∈S) : 1≤finrank K (Pen.map (evalRingHom z)).mulVecLin.ker := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
    have jrange := Finset.mem_Icc.mp hj
    by_cases eq : t=1
    · have j₂ : 2≤j := by simpa only [lo,eq,ite_true] using jrange.1
      have tl : j+1≤d := by omega
      obtain ⟨k,rfl⟩ : ∃ k, j=k+1 := ⟨j-1,by omega⟩
      change 1≤finrank K ((shiftedChainPencil (t := t) Q T D G).map
        (evalRingHom (((k+2:ℕ):K)))).mulVecLin.ker
      rw [eq]
      exact pair visible G k (by omega) (by omega) split.sup_eq_top
    · have hLo : 1≤lo := by dsimp [lo]; split <;> decide
      exact P.actual_chain_sample_nullity anchor origin units top tri ac visible G L.toLinearMap
        (by omega) (by omega) (by omega) split.sup_eq_top hidden
  let ℓ := Fintype.card I
  let m := finrank K ((I → K) ⧸ W)
  have cardI : ℓ=c-1 := physical_block_card (a₀.trans_le ac) last
  have quotient : m+g=ℓ := by simpa only [Fintype.card_fin] using cardQ
  have width' : ℓ+g*g+loss≤d+2 := cardI.symm ▸ width
  have budget : Fintype.card (Fin (t+1) × I) <
      S.card+t+(t-loss)+(t*Fintype.card (Fin m)+Fintype.card (Fin h)) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,Nat.add_mul,one_mul]
    change t*ℓ+ℓ<S.card+t+(t-loss)+(t*m+h)
    have mult := congrArg (fun e : ℕ => t*e) quotient
    rw [Nat.mul_add] at mult
    have each := congrArg (fun e : ℕ => e*g) ht
    rw [Nat.add_mul] at each
    by_cases one : t=1
    · have hlo : lo=2 := by simp [lo,one]
      have small : h≤h*g := Nat.le_mul_of_pos_right _ (by omega)
      rcases tight with lg|w
      · omega
      · have w' : ℓ+g*g+loss≤d+1 := cardI.symm ▸ w
        omega
    · have hlo : lo=1 := by simp [lo,one]
      rcases tight with lg|w
      · omega
      · have w' : ℓ+g*g+loss≤d+1 := cardI.symm ▸ w
        omega
  have ker := shiftedChainPencil_rational_kernel_of_paid_samples Q T D G
    ontoQ ontoG S noZero budget sample zero infi
  have joint : Disjoint D.ker Q.ker := by rw [dKer,qKer]; exact vis
  have guard : IsCompl G.ker (D.ker ⊓ T.ker : Submodule K (I → K)) := by
    rw [hEq]
    exact split
  have lead : Disjoint (D.ker.map T) ((D.ker ⊓ T.ker : Submodule K (I → K)).map Q) := by
    rw [hEq,dKer]
    change Disjoint (B.ker.map (L.toLinearMap.comp A)) (H.map (L.toLinearMap.comp W.mkQ))
    rw [Submodule.map_comp,Submodule.map_comp]
    apply Submodule.disjoint_def.mpr
    rintro _ ⟨u,hu,rfl⟩ ⟨z,hz,eq⟩
    have e : z=u := L.injective eq
    rw [e] at hz
    rw [Submodule.disjoint_def.mp noPred _ hu hz,map_zero]
  have dMat : D.toMatrix'.mulVecLin.ker=B.ker := by
    rw [show D.toMatrix'.mulVecLin=D from LinearMap.ext fun v => LinearMap.toMatrix'_mulVec D v,dKer]
  have pencilDim := rationalPencilKernel_finrank_le T.toMatrix' D.toMatrix'
  rw [dMat,dimC] at pencilDim
  have cash : finrank (RatFunc K) (rationalPencilKernel T.toMatrix' D.toMatrix' 0) ≤
      finrank K (D.ker ⊓ T.ker : Submodule K (I → K))+t := by
    rw [hEq,show finrank K H+t=g from ht]
    exact pencilDim
  exact ⟨G,ontoG,split,
    shiftedChainPencil_matrix_transfer_with_final_basis_of_rational_kernel Q T D G joint guard lead cash ker⟩

/-- A paid guard and a stable primitive-kernel subspace suffice
for the same rational transfer and the same literal final basis.
The allowed leading loss is charged explicitly against width. -/
theorem ResidualBand.anchored_matrix_transfer_with_final_basis_of_clock_subspace
    {K : Type*} [Field K] {d g a c loss : ℕ} (P : ResidualBand K d g)
    (anchor : P.x 0=0) (origin : ∀ w∈P.W, w 0=0)
    (units : ∀ k : ℕ, 0<k → k≤d → (k:K)≠0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 3≤g) (a₀ : 0<a) (ac : a≤c) (last : c≤d+1)
    (width : c-1+g*g+loss≤d+2)
    (read : ∀ w∈P.W, (∀ v∈rowPrefix K (d+1) a ⊓ annih P.primitiveSpace,
      row v (P.primitiveMatrix.mulVecLin w)=0) → w=0) :
    let I := PhysicalPrefix (d+1) c
    let W := prefixErrors P.W c
    let L := (Module.finBasis K ((I → K) ⧸ W)).equivFun
    let Q := (L.toLinearMap.comp W.mkQ).toMatrix'
    let D := (L.toLinearMap.comp (prefixPrimitive P.primitiveMatrix P.W c)).toMatrix'
    let T := (L.toLinearMap.comp (prefixClock P.x P.W c)).toMatrix'
    let H := (prefixPrimitive P.primitiveMatrix P.W c).ker ⊓ (prefixClock P.x P.W c).ker
    let h := finrank K H
    let t := g-h
    let Db := prefixPrimitive P.primitiveMatrix P.W c
    let Tb := prefixClock P.x P.W c
    finrank K Db.ker=g →
    ∀ S : Submodule K (I → K), S≤Db.ker → (∀ v∈S, (fun i : I => P.x i.val)*v∈S) →
      g≤finrank K S+loss →
    h<g → Disjoint Db.ker W → Disjoint (Db.ker.map Tb) (H.map W.mkQ) →
    (∀ z∈H, ∀ i : I, i.val.val<a → z i=0) →
    ((∀ w∈P.W, (∀ i : Fin (d+1), i.val<a → w i=0) → w=0) →
     ∀ (J : (I → K) →ₗ[K] (Fin h → K)) (k : ℕ), 0<k → k+2≤d → J.ker ⊔ H=⊤ →
      let M := shiftedChainPencil (t := 1) (L.toLinearMap.comp W.mkQ)
        (L.toLinearMap.comp Tb) (L.toLinearMap.comp Db) J
      1≤finrank K (M.map (evalRingHom (((k+2 : ℕ):K)))).mulVecLin.ker) →
    ∃ J : (I → K) →ₗ[K] (Fin h → K), Function.Surjective J ∧ IsCompl J.ker H ∧
      ∃ (r : ℕ) (U : Matrix I (Fin r) (RatFunc K)) (G : Matrix (Fin r) (Fin r) (RatFunc K)),
        0<r ∧ Function.Injective U.mulVecLin ∧ IsUnit G ∧
        Disjoint ((rationalRead D).ker ⊓ (rationalRead T).ker) (LinearMap.range U.mulVecLin) ∧
        (∀ j, (fun i => U i j) ∈ rationalPencilKernel T D 0) ∧
        (Q.map (algebraMap K (RatFunc K)) * U.map (parameterShift (1:K)) * G =
          T.map (algebraMap K (RatFunc K)) * U) ∧
        ∃ V : Matrix (Fin (t+1) × I) (Fin r) (RatFunc K),
          let A := shiftedChainPencil (t := t) (L.toLinearMap.comp W.mkQ)
            (L.toLinearMap.comp (prefixClock P.x P.W c))
            (L.toLinearMap.comp (prefixPrimitive P.primitiveMatrix P.W c)) J
          LinearMap.range V.mulVecLin = (A.map (algebraMap K[X] (RatFunc K))).mulVecLin.ker ∧
          V.submatrix (fun i => (Fin.last t,i)) id = U.map (parameterShift (t:K)) := by
  intro I W L Qm Dm Tm H h t B A dimC Stable good stay enough hlt vis noPred hidden pair
  exact P.anchored_matrix_transfer_with_final_basis_of_width_charge anchor origin units top tri
    (by omega) a₀ ac last width (Or.inl large) read dimC Stable good stay enough hlt vis noPred hidden pair

private theorem ResidualBand.anchored_supported_matrix_transfer_with_final_basis_of_width_charge
    {K : Type*} [Field K] {d g a b p c : ℕ} (P : ResidualBand K d g)
    (anchor : P.x 0=0) (origin : ∀ w∈P.W, w 0=0)
    (units : ∀ k : ℕ, 0<k → k≤d → (k:K)≠0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 2≤g) (a₀ : 0<a) (ab : a≤b) (bp : b≤p) (pc : p≤c) (last : c≤d+1)
    (width : c-1+g*g≤d+2) (tight : 3≤g ∨ c-1+g*g≤d+1) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C₀ ⊓ annih P.W
    rowLevel T₀ Y 0 a=rowLevel T₀ Y 0 b → rowLevel T₀ Y 0 p=rowLevel T₀ Y 0 c →
    g≤rowIngress T₀ 0 a b → g≤rowIngress T₀ 0 p c →
    (g<c-p ∨ finrank K ((prefixPrimitive P.primitiveMatrix P.W c).ker ⊓ (prefixClock P.x P.W c).ker :
      Submodule K (PhysicalPrefix (d+1) c → K)) < g) →
    let I := PhysicalPrefix (d+1) c
    let W := prefixErrors P.W c
    let L := (Module.finBasis K ((I → K) ⧸ W)).equivFun
    let Q := (L.toLinearMap.comp W.mkQ).toMatrix'
    let D := (L.toLinearMap.comp (prefixPrimitive P.primitiveMatrix P.W c)).toMatrix'
    let T := (L.toLinearMap.comp (prefixClock P.x P.W c)).toMatrix'
    let H := (prefixPrimitive P.primitiveMatrix P.W c).ker ⊓ (prefixClock P.x P.W c).ker
    let h := finrank K H
    let t := g-h
    ∃ J : (I → K) →ₗ[K] (Fin h → K), Function.Surjective J ∧ IsCompl J.ker H ∧
      ∃ (r : ℕ) (U : Matrix I (Fin r) (RatFunc K)) (G : Matrix (Fin r) (Fin r) (RatFunc K)),
        0<r ∧ Function.Injective U.mulVecLin ∧ IsUnit G ∧
        Disjoint ((rationalRead D).ker ⊓ (rationalRead T).ker) (LinearMap.range U.mulVecLin) ∧
        (∀ j, (fun i => U i j) ∈ rationalPencilKernel T D 0) ∧
        (Q.map (algebraMap K (RatFunc K)) * U.map (parameterShift (1:K)) * G =
          T.map (algebraMap K (RatFunc K)) * U) ∧
        ∃ V : Matrix (Fin (t+1) × I) (Fin r) (RatFunc K),
          let A := shiftedChainPencil (t := t) (L.toLinearMap.comp W.mkQ)
            (L.toLinearMap.comp (prefixClock P.x P.W c))
            (L.toLinearMap.comp (prefixPrimitive P.primitiveMatrix P.W c)) J
          LinearMap.range V.mulVecLin = (A.map (algebraMap K[X] (RatFunc K))).mulVecLin.ker ∧
          V.submatrix (fun i => (Fin.last t,i)) id = U.map (parameterShift (t:K)) := by
  classical
  intro T₀ C₀ Y flat₁ flat₂ paid₁ paid₂ liveWidth I W L Qm Dm Tm H h t
  let bc := bp.trans pc
  let ac := ab.trans bc
  let p₀ := a₀.trans_le (ab.trans bp)
  let X : Module.End K (I → K) := LinearMap.mulLeft K (fun i => P.x i.val)
  let A := prefixClock P.x P.W c
  let B := prefixPrimitive P.primitiveMatrix P.W c
  obtain ⟨_,dimC,sC⟩ := P.anchored_supported_block_kernel tri origin top p₀ pc last flat₂ paid₂
  change finrank K B.ker=g at dimC
  have sB := (P.anchored_supported_block_kernel tri origin top a₀ ab
    (bc.trans last) flat₁ paid₁).2.2
  have supp (z : I → K) (hz : z∈B.ker) : z ∘ physicalPrefixInclusion bc=0 :=
    funext fun i => congrFun (sC z hz) (physicalPrefixInclusion bp i)
  have hidden (z : I → K) (hz : z∈H) (i : I) (hi : i.val.val<a) : z i=0 :=
    congrFun (sC z hz.1) ⟨i.val,i.property.1,hi.trans_le (ab.trans bp)⟩
  obtain ⟨stable,rank⟩ := P.anchored_supported_terminal_clock_kernel tri origin top anchor units
    p₀ pc last flat₂ paid₂
  have hlt : h<g := liveWidth.elim rank id
  have read := (P.weak_plateau_detection tri origin top a₀ ab (bc.trans last)
    flat₁ paid₁ le_rfl (ac.trans last)).2.2
  have vis := P.prefix_primitive_disjoint_of_head_read tri origin ac read
  have noPred : Disjoint (B.ker.map A) (H.map W.mkQ) := by
    have det : Disjoint B.ker W.mkQ.ker := by rw [Submodule.ker_mkQ]; exact vis
    exact diagonalClock_no_predecessor (fun i : I => P.x i.val) B.ker W.mkQ det stable
  refine P.anchored_matrix_transfer_with_final_basis_of_width_charge (loss := 0) anchor origin units
    top tri large a₀ ac last (by simpa only [add_zero] using width)
    (by simpa only [add_zero] using tight) read
    dimC B.ker le_rfl stable (by rw [dimC,add_zero]) hlt vis noPred hidden ?_
  intro visible G k start bound cover
  exact P.actual_supported_pair_sample_nullity anchor origin units top tri ab bc
    visible sB supp G L.toLinearMap start bound cover

/-- The paid supported transfer, with the same guard and a basis
of the entire shifted-chain kernel whose literal final coordinates
are the translated moving columns. -/
theorem ResidualBand.anchored_supported_matrix_transfer_with_final_basis
    {K : Type*} [Field K] {d g a b p c : ℕ} (P : ResidualBand K d g)
    (anchor : P.x 0=0) (origin : ∀ w∈P.W, w 0=0)
    (units : ∀ k : ℕ, 0<k → k≤d → (k:K)≠0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 3≤g) (a₀ : 0<a) (ab : a≤b) (bp : b≤p) (pc : p≤c) (last : c≤d+1)
    (width : c-1+g*g≤d+2) (liveWidth : g<c-p) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C₀ ⊓ annih P.W
    rowLevel T₀ Y 0 a=rowLevel T₀ Y 0 b → rowLevel T₀ Y 0 p=rowLevel T₀ Y 0 c →
    g≤rowIngress T₀ 0 a b → g≤rowIngress T₀ 0 p c →
    let I := PhysicalPrefix (d+1) c
    let W := prefixErrors P.W c
    let L := (Module.finBasis K ((I → K) ⧸ W)).equivFun
    let Q := (L.toLinearMap.comp W.mkQ).toMatrix'
    let D := (L.toLinearMap.comp (prefixPrimitive P.primitiveMatrix P.W c)).toMatrix'
    let T := (L.toLinearMap.comp (prefixClock P.x P.W c)).toMatrix'
    let H := (prefixPrimitive P.primitiveMatrix P.W c).ker ⊓ (prefixClock P.x P.W c).ker
    let h := finrank K H
    let t := g-h
    ∃ J : (I → K) →ₗ[K] (Fin h → K), Function.Surjective J ∧ IsCompl J.ker H ∧
      ∃ (r : ℕ) (U : Matrix I (Fin r) (RatFunc K)) (G : Matrix (Fin r) (Fin r) (RatFunc K)),
        0<r ∧ Function.Injective U.mulVecLin ∧ IsUnit G ∧
        Disjoint ((rationalRead D).ker ⊓ (rationalRead T).ker) (LinearMap.range U.mulVecLin) ∧
        (∀ j, (fun i => U i j) ∈ rationalPencilKernel T D 0) ∧
        (Q.map (algebraMap K (RatFunc K)) * U.map (parameterShift (1:K)) * G =
          T.map (algebraMap K (RatFunc K)) * U) ∧
        ∃ V : Matrix (Fin (t+1) × I) (Fin r) (RatFunc K),
          let A := shiftedChainPencil (t := t) (L.toLinearMap.comp W.mkQ)
            (L.toLinearMap.comp (prefixClock P.x P.W c))
            (L.toLinearMap.comp (prefixPrimitive P.primitiveMatrix P.W c)) J
          LinearMap.range V.mulVecLin = (A.map (algebraMap K[X] (RatFunc K))).mulVecLin.ker ∧
          V.submatrix (fun i => (Fin.last t,i)) id = U.map (parameterShift (t:K)) := by
  intro T₀ C₀ Y flat₁ flat₂ paid₁ paid₂ I W L Qm Dm Tm H h t
  exact P.anchored_supported_matrix_transfer_with_final_basis_of_width_charge anchor origin units top tri
    (by omega) a₀ ab bp pc last width (Or.inl large) flat₁ flat₂ paid₁ paid₂ (Or.inl liveWidth)

/-- The actual fully supported transfer also covers a two-error
bank when one more physical width is available to pay the finite
samples. The last-state basis and one-shift predecessor are the
same as in the wider supported entrance. -/
theorem ResidualBand.anchored_supported_tight_matrix_transfer_with_final_basis
    {K : Type*} [Field K] {d g a b p c : ℕ} (P : ResidualBand K d g)
    (anchor : P.x 0=0) (origin : ∀ w∈P.W, w 0=0)
    (units : ∀ k : ℕ, 0<k → k≤d → (k:K)≠0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 2≤g) (a₀ : 0<a) (ab : a≤b) (bp : b≤p) (pc : p≤c) (last : c≤d+1)
    (width : c-1+g*g≤d+1) (liveWidth : g<c-p) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C₀ ⊓ annih P.W
    rowLevel T₀ Y 0 a=rowLevel T₀ Y 0 b → rowLevel T₀ Y 0 p=rowLevel T₀ Y 0 c →
    g≤rowIngress T₀ 0 a b → g≤rowIngress T₀ 0 p c →
    let I := PhysicalPrefix (d+1) c
    let W := prefixErrors P.W c
    let L := (Module.finBasis K ((I → K) ⧸ W)).equivFun
    let Q := (L.toLinearMap.comp W.mkQ).toMatrix'
    let D := (L.toLinearMap.comp (prefixPrimitive P.primitiveMatrix P.W c)).toMatrix'
    let T := (L.toLinearMap.comp (prefixClock P.x P.W c)).toMatrix'
    let H := (prefixPrimitive P.primitiveMatrix P.W c).ker ⊓ (prefixClock P.x P.W c).ker
    let h := finrank K H
    let t := g-h
    ∃ J : (I → K) →ₗ[K] (Fin h → K), Function.Surjective J ∧ IsCompl J.ker H ∧
      ∃ (r : ℕ) (U : Matrix I (Fin r) (RatFunc K)) (G : Matrix (Fin r) (Fin r) (RatFunc K)),
        0<r ∧ Function.Injective U.mulVecLin ∧ IsUnit G ∧
        Disjoint ((rationalRead D).ker ⊓ (rationalRead T).ker) (LinearMap.range U.mulVecLin) ∧
        (∀ j, (fun i => U i j) ∈ rationalPencilKernel T D 0) ∧
        (Q.map (algebraMap K (RatFunc K)) * U.map (parameterShift (1:K)) * G =
          T.map (algebraMap K (RatFunc K)) * U) ∧
        ∃ V : Matrix (Fin (t+1) × I) (Fin r) (RatFunc K),
          let A := shiftedChainPencil (t := t) (L.toLinearMap.comp W.mkQ)
            (L.toLinearMap.comp (prefixClock P.x P.W c))
            (L.toLinearMap.comp (prefixPrimitive P.primitiveMatrix P.W c)) J
          LinearMap.range V.mulVecLin = (A.map (algebraMap K[X] (RatFunc K))).mulVecLin.ker ∧
          V.submatrix (fun i => (Fin.last t,i)) id = U.map (parameterShift (t:K)) := by
  intro T₀ C₀ Y flat₁ flat₂ paid₁ paid₂ I W L Qm Dm Tm H h t
  exact P.anchored_supported_matrix_transfer_with_final_basis_of_width_charge anchor origin units top tri
    large a₀ ab bp pc last (width.trans (Nat.le_succ _)) (Or.inr width) flat₁ flat₂ paid₁ paid₂ (Or.inl liveWidth)

/-- The tighter entrance only needs the actual live joint-kernel
dimension, including when a two-row terminal block has a proper
clock but is no wider than the two-error budget. -/
theorem ResidualBand.anchored_supported_tight_matrix_transfer_of_live_joint
    {K : Type*} [Field K] {d g a b p c : ℕ} (P : ResidualBand K d g)
    (anchor : P.x 0=0) (origin : ∀ w∈P.W, w 0=0)
    (units : ∀ k : ℕ, 0<k → k≤d → (k:K)≠0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 2≤g) (a₀ : 0<a) (ab : a≤b) (bp : b≤p) (pc : p≤c) (last : c≤d+1)
    (width : c-1+g*g≤d+1) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C₀ ⊓ annih P.W
    rowLevel T₀ Y 0 a=rowLevel T₀ Y 0 b → rowLevel T₀ Y 0 p=rowLevel T₀ Y 0 c →
    g≤rowIngress T₀ 0 a b → g≤rowIngress T₀ 0 p c →
    finrank K ((prefixPrimitive P.primitiveMatrix P.W c).ker ⊓ (prefixClock P.x P.W c).ker :
      Submodule K (PhysicalPrefix (d+1) c → K))<g →
    let I := PhysicalPrefix (d+1) c
    let W := prefixErrors P.W c
    let L := (Module.finBasis K ((I → K) ⧸ W)).equivFun
    let Q := (L.toLinearMap.comp W.mkQ).toMatrix'
    let D := (L.toLinearMap.comp (prefixPrimitive P.primitiveMatrix P.W c)).toMatrix'
    let T := (L.toLinearMap.comp (prefixClock P.x P.W c)).toMatrix'
    let H := (prefixPrimitive P.primitiveMatrix P.W c).ker ⊓ (prefixClock P.x P.W c).ker
    let h := finrank K H
    let t := g-h
    ∃ J : (I → K) →ₗ[K] (Fin h → K), Function.Surjective J ∧ IsCompl J.ker H ∧
      ∃ (r : ℕ) (U : Matrix I (Fin r) (RatFunc K)) (G : Matrix (Fin r) (Fin r) (RatFunc K)),
        0<r ∧ Function.Injective U.mulVecLin ∧ IsUnit G ∧
        Disjoint ((rationalRead D).ker ⊓ (rationalRead T).ker) (LinearMap.range U.mulVecLin) ∧
        (∀ j, (fun i => U i j) ∈ rationalPencilKernel T D 0) ∧
        (Q.map (algebraMap K (RatFunc K)) * U.map (parameterShift (1:K)) * G =
          T.map (algebraMap K (RatFunc K)) * U) ∧
        ∃ V : Matrix (Fin (t+1) × I) (Fin r) (RatFunc K),
          let A := shiftedChainPencil (t := t) (L.toLinearMap.comp W.mkQ)
            (L.toLinearMap.comp (prefixClock P.x P.W c))
            (L.toLinearMap.comp (prefixPrimitive P.primitiveMatrix P.W c)) J
          LinearMap.range V.mulVecLin = (A.map (algebraMap K[X] (RatFunc K))).mulVecLin.ker ∧
          V.submatrix (fun i => (Fin.last t,i)) id = U.map (parameterShift (t:K)) := by
  intro T₀ C₀ Y flat₁ flat₂ paid₁ paid₂ live I W L Qm Dm Tm H h t
  exact P.anchored_supported_matrix_transfer_with_final_basis_of_width_charge anchor origin units top tri
    large a₀ ab bp pc last (width.trans (Nat.le_succ _)) (Or.inr width) flat₁ flat₂ paid₁ paid₂ (Or.inr live)

/-- The actual samples of any two fully supported, paid plateaus
give an invertible moving transfer under the same width and live
terminal guards. The literal earlier head is retained, including
in the one-shift construction. -/
theorem ResidualBand.anchored_supported_invertible_matrix_transfer
    {K : Type*} [Field K] {d g a b p c : ℕ} (P : ResidualBand K d g)
    (anchor : P.x 0=0) (origin : ∀ w∈P.W, w 0=0)
    (units : ∀ k : ℕ, 0<k → k≤d → (k:K)≠0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 3≤g) (a₀ : 0<a) (ab : a≤b) (bp : b≤p) (pc : p≤c) (last : c≤d+1)
    (width : c-1+g*g≤d+2) (liveWidth : g<c-p) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C₀ ⊓ annih P.W
    rowLevel T₀ Y 0 a=rowLevel T₀ Y 0 b → rowLevel T₀ Y 0 p=rowLevel T₀ Y 0 c →
    g≤rowIngress T₀ 0 a b → g≤rowIngress T₀ 0 p c →
    let I := PhysicalPrefix (d+1) c
    let W := prefixErrors P.W c
    let L := (Module.finBasis K ((I → K) ⧸ W)).equivFun
    let Q := (L.toLinearMap.comp W.mkQ).toMatrix'
    let D := (L.toLinearMap.comp (prefixPrimitive P.primitiveMatrix P.W c)).toMatrix'
    let T := (L.toLinearMap.comp (prefixClock P.x P.W c)).toMatrix'
    ∃ (r : ℕ) (U : Matrix I (Fin r) (RatFunc K)) (G : Matrix (Fin r) (Fin r) (RatFunc K)),
        0<r ∧ Function.Injective U.mulVecLin ∧ IsUnit G ∧
        Disjoint ((rationalRead D).ker ⊓ (rationalRead T).ker) (LinearMap.range U.mulVecLin) ∧
        (∀ j, (fun i => U i j) ∈ rationalPencilKernel T D 0) ∧
        Q.map (algebraMap K (RatFunc K)) * U.map (parameterShift (1:K)) * G =
          T.map (algebraMap K (RatFunc K)) * U := by
  intro T₀ C₀ Y flat₁ flat₂ paid₁ paid₂ I W L Q D T
  obtain ⟨_,_,_,r,U,M,pos,inj,unit,apart,pencil,transfer,_⟩ :=
    P.anchored_supported_matrix_transfer_with_final_basis anchor origin units top tri large
      a₀ ab bp pc last width liveWidth flat₁ flat₂ paid₁ paid₂
  exact ⟨r,U,M,pos,inj,unit,apart,pencil,transfer⟩

end RKResearch.Certified.Graded.Chronological
