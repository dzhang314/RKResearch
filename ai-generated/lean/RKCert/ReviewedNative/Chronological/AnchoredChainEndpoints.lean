module

public import RKCert.ReviewedNative.Chronological.AnchoredSampleBudget
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Lean.Elab.Tactic.Omega

public section

/-! # The two rank losses of the guarded shifted chain

At zero put a clock-kernel vector in the first state and zero in the
remaining states. At infinity iterate the clock on a primitive-kernel
vector. Both witnesses satisfy the unchanged shift and head reads. -/

namespace RKResearch.Certified.Graded.Chronological

open Module Polynomial

section Generic

variable {K ι κ η : Type*} [Field K] [Fintype ι] [DecidableEq ι] {t : ℕ}

private theorem rank_of_injected_submodule {U V : Type*} [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [FiniteDimensional K U] [FiniteDimensional K V]
    (E : U →ₗ[K] V) (inj : Function.Injective E) (S : Submodule K U) (H : Submodule K V)
    (inside : S.map E ≤ H) : finrank K S ≤ finrank K H :=
  (Submodule.equivMapOfInjective E inj S).finrank_eq.le.trans (Submodule.finrank_mono inside)

private def zeroShiftedInitial : (ι → K) →ₗ[K] (Fin (t+1) × ι → K) :=
  LinearMap.pi fun j => if j.1=0 then LinearMap.proj j.2 else 0

omit [Fintype ι] [DecidableEq ι] in
private theorem zeroShiftedInitial_injective :
    Function.Injective (zeroShiftedInitial (K := K) (ι := ι) (t := t)) := by
  intro v w h
  funext j
  have eq := congrFun h ((0 : Fin (t+1)),j)
  simpa only [zeroShiftedInitial,LinearMap.pi_apply,ite_true,LinearMap.proj_apply] using eq

private theorem zeroShiftedInitial_mem
    (P T D : (ι → K) →ₗ[K] (κ → K)) (G : (ι → K) →ₗ[K] (η → K))
    (v : ι → K) (hv : v∈T.ker ⊓ G.ker) :
    zeroShiftedInitial (t := t) v∈
      ((shiftedChainPencil (t := t) P T D G).map (evalRingHom (0:K))).mulVecLin.ker := by
  let r (i : Fin (t+1)) := if i=0 then v else 0
  have fe : zeroShiftedInitial (t := t) v = fun j => r j.1 j.2 := by
    funext j
    by_cases h : j.1=0 <;> simp [zeroShiftedInitial,r,h]
  rw [fe,shiftedChainPencil_sample_iff]
  have z := LinearMap.mem_ker.mp hv.1
  refine ⟨?_,?_,?_⟩
  · intro i
    by_cases h : i=0
    · subst i
      simp [r,z]
    · simp [r,h]
  · funext i k
    change P (r i.succ) k - T (r i.castSucc) k = 0
    rw [show r i.succ=0 by simp [r,Fin.succ_ne_zero],map_zero,Pi.zero_apply]
    by_cases h : i.castSucc=0 <;> simp [r,h,z]
  · simpa [r] using LinearMap.mem_ker.mp hv.2

/-- The first state alone gives the finite zero-endpoint nullity. -/
theorem shiftedChainPencil_zero_nullity
    (P T D : (ι → K) →ₗ[K] (κ → K)) (G : (ι → K) →ₗ[K] (η → K)) :
    finrank K (T.ker ⊓ G.ker : Submodule K (ι → K)) ≤
      finrank K ((shiftedChainPencil (t := t) P T D G).map (evalRingHom (0:K))).mulVecLin.ker := by
  apply rank_of_injected_submodule zeroShiftedInitial zeroShiftedInitial_injective
  rintro _ ⟨v,hv,rfl⟩
  exact zeroShiftedInitial_mem P T D G v hv

/-- A last-state coordinate pivot removes none of the zero-endpoint
clock-kernel witnesses. The initial states are literal, and
every witness has every later state zero. -/
theorem shiftedChainPencil_zero_final_pivot_nullity
    (P T D : (ι → K) →ₗ[K] (κ → K)) (G : (ι → K) →ₗ[K] (η → K))
    (positive : 0<t) (j : ι) :
    finrank K (T.ker ⊓ G.ker : Submodule K (ι → K)) ≤
      finrank K (((shiftedChainPencil (t := t) P T D G).map (evalRingHom (0:K))).mulVecLin.ker ⊓
        (LinearMap.proj (Fin.last t,j) : (Fin (t+1) × ι → K) →ₗ[K] K).ker : Submodule K (Fin (t+1) × ι → K)) := by
  apply rank_of_injected_submodule zeroShiftedInitial zeroShiftedInitial_injective
  rintro _ ⟨v,hv,rfl⟩
  refine ⟨zeroShiftedInitial_mem P T D G v hv,LinearMap.mem_ker.mpr ?_⟩
  have nz : Fin.last t≠0 := fun eq => (Nat.ne_of_gt positive) (congrArg Fin.val eq)
  simp only [LinearMap.proj_apply,zeroShiftedInitial,LinearMap.pi_apply,ite_eq_right nz,LinearMap.zero_apply]

/-- Iterating the clock on a stable primitive-kernel subspace gives
infinity witnesses with independently prescribed first states. -/
theorem shiftedChainPencil_infinity_nullity [Fintype κ] [DecidableEq κ] [DecidableEq η]
    (P T D : (ι → K) →ₗ[K] (κ → K)) (G : (ι → K) →ₗ[K] (η → K))
    (X : Module.End K (ι → K)) (relation : T = P.comp X)
    (S : Submodule K (ι → K)) (killed : S ≤ D.ker)
    (stable : ∀ v∈S, X v∈S) :
    finrank K (S ⊓ G.ker : Submodule K (ι → K)) ≤
      finrank K (affineLeading (shiftedChainPencil (t := t) P T D G) shiftedChainVariableRows).mulVecLin.ker := by
  let f : (ι → K) →ₗ[K] (Fin (t+1) × ι → K) :=
    LinearMap.pi fun j => (LinearMap.proj j.2).comp (X^j.1.val)
  have inject : Function.Injective f := by
    intro v w h
    funext j
    have eq := congrFun h ((0 : Fin (t+1)),j)
    change (X^((0 : Fin (t+1)).val)) v j = (X^((0 : Fin (t+1)).val)) w j at eq
    rw [Fin.val_zero,pow_zero] at eq
    exact eq
  apply rank_of_injected_submodule f inject
  rintro _ ⟨v,hv,rfl⟩
  let r (i : Fin (t+1)) := (X^i.val) v
  change (fun j : Fin (t+1) × ι => r j.1 j.2) ∈ _
  rw [shiftedChainPencil_leading_iff]
  have stays (n : ℕ) : (X^n) v∈S := by
    induction n with
    | zero => rw [pow_zero]; exact hv.1
    | succ n ih => rw [pow_succ']; exact stable _ ih
  refine ⟨fun i => LinearMap.mem_ker.mp (killed (stays i.val)),?_,?_⟩
  · funext i k
    change P ((X^(i.val+1)) v) k-T ((X^i.val) v) k=0
    rw [pow_succ',relation]
    change P (X ((X^i.val) v)) k-P (X ((X^i.val) v)) k=0
    rw [sub_self]
  · change G ((X^(0:ℕ)) v)=0
    rw [pow_zero]
    exact LinearMap.mem_ker.mp hv.2

end Generic

private theorem complement_kernel_count {K U : Type*} [Field K] [AddCommGroup U] [Module K U]
    [FiniteDimensional K U] (S G H : Submodule K U) (hs : H≤S) (split : IsCompl G H) :
    finrank K (S ⊓ G : Submodule K U) + finrank K H = finrank K S := by
  have cover : (S ⊓ G) ⊔ H = S := by
    apply le_antisymm (sup_le inf_le_left hs)
    intro v hv
    obtain ⟨u,hu,z,hz,rfl⟩ := Submodule.mem_sup.mp (split.sup_eq_top.ge Submodule.mem_top : v ∈ G⊔H)
    exact Submodule.mem_sup.mpr ⟨u,⟨(S.add_mem_iff_left (hs hz)).mp hv,hu⟩,z,hz,rfl⟩
  have apart : (S ⊓ G) ⊓ H = ⊥ := (split.disjoint.mono_left inf_le_right).eq_bot
  have size := (S ⊓ G : Submodule K U).finrank_sup_add_finrank_inf_eq H
  rw [cover,apart,finrank_bot,add_zero] at size
  exact size.symm

/-- Both endpoint nullities in the actual first-deficient guarded
pencil are at least g−h, with h the joint-kernel dimension. Its
zero-clock part still satisfies 2h≤g. -/
theorem ResidualBand.first_deficient_guarded_endpoint_nullities
    {K κ η : Type*} [Field K] [Fintype κ] [DecidableEq κ] [DecidableEq η] {d g t : ℕ}
    (P : ResidualBand K d g) (anchor : P.x 0=0)
    (origin : ∀ w∈P.W, w 0=0) (units : ∀ k : ℕ, 0<k → k≤d → (k:K) ≠ 0)
    (top : P.TopPaid) (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 2≤g) (near : 2*g*g+5*g≤d+1)
    (G : (PhysicalPrefix (d+1) (g*g+5*g) → K) →ₗ[K] (η → K))
    (L : ((PhysicalPrefix (d+1) (g*g+5*g) → K) ⧸ prefixErrors P.W (g*g+5*g)) →ₗ[K] (κ → K)) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (Reverse.annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T₀ (C₀ ⊓ Reverse.annih P.W)
    let c := g*g+5*g
    let I := PhysicalPrefix (d+1) c
    let W := prefixErrors P.W c
    let B := prefixPrimitive P.primitiveMatrix P.W c
    let T := prefixClock P.x P.W c
    let H : Submodule K (I → K) := B.ker ⊓ T.ker
    rowIngress T₀ 0 (e (g-1)+1) (e g) < g →
    IsCompl G.ker H →
    let h := finrank K H
    let A := shiftedChainPencil (t := t) (L.comp W.mkQ) (L.comp T) (L.comp B) G
    let R := shiftedChainVariableRows (t := t) (κ := κ) (η := η)
    2*h≤g ∧
      g-h ≤ finrank K (A.map (evalRingHom (0:K))).mulVecLin.ker ∧
      g-h ≤ finrank K (affineLeading A R).mulVecLin.ker := by
  classical
  intro T₀ C₀ e c I W B T H short split h A R
  let b := g*g+3*g
  let J := {i : Fin (d+1) // b ≤ i.val ∧ i.val<c}
  let D := (P.primitiveMatrix.submatrix (Subtype.val : J → Fin (d+1))
    (Subtype.val : J → Fin (d+1))).mulVecLin
  let f : J ↪ I :=
    ⟨fun i => ⟨i.val,by have := i.property.1; omega,i.property.2⟩,
      fun _ _ eq => Subtype.ext (congrArg (fun i : I => i.val) eq)⟩
  let y : J → K := fun j => P.x j.val
  let X : Module.End K (I → K) := LinearMap.mulLeft K (fun i => P.x i.val)
  obtain ⟨ker,Bdim⟩ := P.first_deficient_prefix_kernel tri origin top large near short
  obtain ⟨ontoT,half⟩ := P.first_deficient_pencil_endpoint anchor tri origin top
    (fun j => units _ (by omega) (by omega)) large near short
  have ontoB := (P.first_deficient_prefix_pencil tri origin top large near short).1
  change B.ker = D.ker.map (extendColumn f) at ker
  change finrank K B.ker = g at Bdim
  change Function.Surjective T at ontoT
  change Function.Surjective B at ontoB
  have Tdim : finrank K T.ker=g := by
    have rb := B.finrank_range_add_finrank_ker
    have rt := T.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr ontoB,finrank_top] at rb
    rw [LinearMap.range_eq_top.mpr ontoT,finrank_top] at rt
    exact (Nat.add_left_cancel (rt.trans rb.symm)).trans Bdim
  have numT := complement_kernel_count T.ker G.ker H inf_le_right split
  have numB := complement_kernel_count B.ker G.ker H inf_le_left split
  rw [Tdim] at numT
  change finrank K (T.ker ⊓ G.ker : Submodule K (I → K)) + h = g at numT
  rw [Bdim] at numB
  change finrank K (B.ker ⊓ G.ker : Submodule K (I → K)) + h = g at numB
  have keep : ∀ v∈B.ker, X v∈B.ker := by
    obtain ⟨_,_,comm⟩ := P.first_deficient_columns tri origin top large near short
    rw [ker]
    rintro _ ⟨w,hw,rfl⟩
    have eq : X (extendColumn f w) = extendColumn f (y*w) := by
      funext i
      change P.x i.val*Function.extend f w 0 i=Function.extend f (y*w) 0 i
      by_cases hit : ∃ j, f j=i
      · obtain ⟨j,rfl⟩ := hit
        simp only [f.injective.extend_apply]
        rfl
      · rw [Function.extend_apply' _ _ _ hit,Function.extend_apply' _ _ _ hit,Pi.zero_apply,mul_zero]
    rw [eq]
    apply Submodule.mem_map_of_mem
    apply LinearMap.mem_ker.mpr
    change D (y*w)=0
    have u : D (y*w) = y*D w := comm w
    rw [u,LinearMap.mem_ker.mp hw,mul_zero]
  have tsub : T.ker ≤ (L.comp T).ker := by
    intro v hv
    exact LinearMap.mem_ker.mpr (by rw [LinearMap.comp_apply,LinearMap.mem_ker.mp hv,map_zero])
  have bsub : B.ker ≤ (L.comp B).ker := by
    intro v hv
    exact LinearMap.mem_ker.mpr (by rw [LinearMap.comp_apply,LinearMap.mem_ker.mp hv,map_zero])
  have zero := shiftedChainPencil_zero_nullity (t := t) (L.comp W.mkQ) (L.comp T) (L.comp B) G
  have lead := shiftedChainPencil_infinity_nullity (t := t) (L.comp W.mkQ)
    (L.comp T) (L.comp B) G X rfl B.ker bsub keep
  have mono := Submodule.finrank_mono (inf_le_inf_right G.ker tsub)
  refine ⟨half,?_,?_⟩
  · exact (show g-h ≤ finrank K (T.ker ⊓ G.ker : Submodule K (I → K)) by omega).trans (mono.trans zero)
  · exact (show g-h ≤ finrank K (B.ker ⊓ G.ker : Submodule K (I → K)) by omega).trans lead

end RKResearch.Certified.Graded.Chronological
