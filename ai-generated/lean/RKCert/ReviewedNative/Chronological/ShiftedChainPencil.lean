module

public import RKCert.ReviewedNative.Chronological.ShiftedChainRows
public import RKCert.ReviewedNative.Chronological.SampledMinor
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Ring

public section

/-! # The polynomial pencil of a guarded shifted chain

The primitive rows of step i read `T - (z+i) D`. Shift rows and the
optional initial-state read are constant. Taking the kernel of the
initial read to be a chosen complement gives the same variable-row
budget as eliminating the common dead kernel in the first state. -/

namespace RKResearch.Certified.Graded.Chronological

open Polynomial Matrix
open scoped Matrix

variable {K ι κ η : Type*} [Field K] {t : ℕ}

/-- Separate variable primitive rows from the constant shift and head rows. -/
abbrev ChainPencilRow (t : ℕ) (κ η : Type*) := (Fin (t+1) × κ) ⊕ ((Fin t × κ) ⊕ η)

section Read

variable (P T D : (ι → K) →ₗ[K] (κ → K)) (G : (ι → K) →ₗ[K] (η → K))

private def stateRead (i : Fin (t+1)) : ((Fin (t+1) × ι) → K) →ₗ[K] (ι → K) :=
  LinearMap.funLeft K K (fun j => (i,j))

private def allStates : ((Fin (t+1) × ι) → K) →ₗ[K] (Fin (t+1) → ι → K) :=
  LinearMap.pi stateRead

private def chainBase : ((Fin (t+1) × ι) → K) →ₗ[K] (ChainPencilRow t κ η → K) :=
  LinearMap.pi fun i =>
    match i with
    | .inl (l,k) => (LinearMap.proj k).comp ((T-(l.val:K) • D).comp (stateRead l))
    | .inr (.inl (l,k)) =>
        (LinearMap.proj k).comp ((LinearMap.proj l).comp ((chainShiftRows P T t).comp allStates))
    | .inr (.inr k) => (LinearMap.proj k).comp (G.comp (stateRead 0))

private def chainSlope : ((Fin (t+1) × ι) → K) →ₗ[K] (ChainPencilRow t κ η → K) :=
  LinearMap.pi fun i =>
    match i with
    | .inl (l,k) => -((LinearMap.proj k).comp (D.comp (stateRead l)))
    | .inr _ => 0

variable [Fintype ι] [DecidableEq ι]

/-- The polynomial system on flattened consecutive states. The head
read may have an empty target, or impose a complement by its kernel. -/
noncomputable def shiftedChainPencil :
    Matrix (ChainPencilRow t κ η) (Fin (t+1) × ι) K[X] :=
  Matrix.of fun i j =>
    C ((chainBase (t := t) P T D G).toMatrix' i j) + X * C ((chainSlope (t := t) D).toMatrix' i j)

private theorem sample_eq_map (a : K) :
    ((shiftedChainPencil (t := t) P T D G).map (evalRingHom a)).mulVecLin =
      chainBase P T D G + a • chainSlope D := by
  have eq : (shiftedChainPencil (t := t) P T D G).map (evalRingHom a) =
      (chainBase (t := t) P T D G + a • chainSlope D).toMatrix' := by
    ext i j
    simp [shiftedChainPencil,LinearMap.toMatrix'_apply]
    exact mul_comm _ _
  rw [eq]
  apply LinearMap.ext
  intro v
  exact LinearMap.toMatrix'_mulVec _ v

/-- Specialization reads exactly the finite consecutive equations. -/
theorem shiftedChainPencil_sample_iff (a : K) (r : Fin (t+1) → ι → K) :
    (fun j : Fin (t+1) × ι => r j.1 j.2) ∈
      ((shiftedChainPencil (t := t) P T D G).map (evalRingHom a)).mulVecLin.ker ↔
    (∀ i : Fin (t+1), T (r i) = (a+(i.val:K)) • D (r i)) ∧
      chainShiftRows P T t r = 0 ∧ G (r 0) = 0 := by
  rw [sample_eq_map,LinearMap.mem_ker]
  let v : Fin (t+1) × ι → K := fun j => r j.1 j.2
  let A : (Fin (t+1) × ι → K) →ₗ[K] (ChainPencilRow t κ η → K) :=
    chainBase P T D G + a • chainSlope D
  change A v = 0 ↔ _
  have p (i : Fin (t+1)) (k : κ) :
      A v (.inl (i,k)) =
        (T (r i) - (a+(i.val:K)) • D (r i)) k := by
    change ((T (r i)) k - (i.val:K) * D (r i) k) + a * (-D (r i) k) =
      T (r i) k - (a+(i.val:K)) * D (r i) k
    ring
  have s (i : Fin t) (k : κ) :
      A v (.inr (.inl (i,k))) =
        chainShiftRows P T t r i k := by
    change chainShiftRows P T t r i k + a * 0 = _
    rw [mul_zero,add_zero]
  have z (k : η) :
      A v (.inr (.inr k)) = G (r 0) k := by
    change G (r 0) k + a*0 = _
    rw [mul_zero,add_zero]
  constructor
  · intro h
    refine ⟨fun i => sub_eq_zero.mp (funext fun k => ?_), ?_, ?_⟩
    · exact (p i k).symm.trans (congrFun h (.inl (i,k)))
    · exact funext fun i => funext fun k => (s i k).symm.trans (congrFun h (.inr (.inl (i,k))))
    · exact funext fun k => (z k).symm.trans (congrFun h (.inr (.inr k)))
  · rintro ⟨h,tv,hg⟩
    funext i
    rcases i with ⟨i,k⟩ | (⟨j,k⟩ | k)
    · change _ = (0 : K)
      rw [p,h,sub_self,Pi.zero_apply]
    · change _ = (0 : K)
      rw [s,tv,Pi.zero_apply,Pi.zero_apply]
    · change _ = (0 : K)
      rw [z,hg,Pi.zero_apply]

/-- The two constant row families remain jointly onto at every finite
specialization, when both the read and the head guard are onto. -/
theorem shiftedChainPencil_constant_onto (a : K)
    (ontoP : Function.Surjective P) (ontoG : Function.Surjective G) :
    Function.Surjective (((shiftedChainPencil (t := t) P T D G).map (evalRingHom a)).submatrix
      (Sum.inr : (Fin t × κ ⊕ η) → ChainPencilRow t κ η) id).mulVecLin := by
  intro z
  obtain ⟨u,hu⟩ := ontoG (fun k => z (.inr k))
  obtain ⟨r,head,shift⟩ := chainShiftRows_lift P T ontoP t u (fun i k => z (.inl (i,k)))
  refine ⟨fun j => r j.1 j.2,?_⟩
  funext i
  change (((shiftedChainPencil (t := t) P T D G).map (evalRingHom a)).mulVecLin
    (fun j => r j.1 j.2)) (.inr i) = z i
  rw [sample_eq_map]
  rcases i with ⟨j,k⟩ | k
  · change (chainShiftRows P T t r j k) + a*0 = z (.inl (j,k))
    simp only [mul_zero,add_zero,shift]
  · change G (r 0) k+a*0 = z (.inr k)
    simp only [head,hu,mul_zero,add_zero]

omit [Fintype ι] in
private theorem stateRead_single_basis (l : Fin (t+1)) (j : Fin (t+1) × ι) :
    stateRead l (Pi.single j (1:K)) = if l = j.1 then Pi.single j.2 1 else 0 := by
  rcases j with ⟨j,s⟩
  by_cases h : l = j
  · subst l
    rw [ite_eq_left rfl]
    funext k
    change (Pi.single (j,s) 1 : Fin (t+1) × ι → K) (j,k) = (Pi.single s 1 : ι → K) k
    by_cases q : k = s
    · subst k
      rw [Pi.single_eq_same,Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne (fun e => q (congrArg Prod.snd e)),Pi.single_eq_of_ne q]
  · rw [ite_eq_right h]
    funext k
    change (Pi.single (j,s) 1 : Fin (t+1) × ι → K) (l,k) = 0
    have q : (l,k) ≠ (j,s) := fun e => h (congrArg Prod.fst e)
    rw [Pi.single_eq_of_ne q]

private theorem chain_read_basis {ρ : Type*} (U : (ι → K) →ₗ[K] (ρ → K))
    (l : Fin (t+1)) (k : ρ) (j : Fin (t+1) × ι) :
    U (stateRead l (Pi.single j 1)) k =
      if l = j.1 then U.toMatrix' k j.2 else 0 := by
  rw [stateRead_single_basis]
  by_cases h : l = j.1
  · simp only [h,ite_true,LinearMap.toMatrix'_apply]
  · simp only [h,ite_false,map_zero,Pi.zero_apply]

private theorem chain_base_primitive (l : Fin (t+1)) (k : κ) (j : Fin (t+1) × ι) :
    (chainBase (t := t) P T D G).toMatrix' (.inl (l,k)) j =
      if l = j.1 then T.toMatrix' k j.2 - (l.val:K)*D.toMatrix' k j.2 else 0 := by
  rw [LinearMap.toMatrix'_apply]
  change T (stateRead l (Pi.single j 1)) k - (l.val:K)*D (stateRead l (Pi.single j 1)) k = _
  rw [chain_read_basis,chain_read_basis]
  by_cases h : l = j.1 <;> simp only [h,ite_true,ite_false,mul_zero,sub_zero]

private theorem chain_base_shift (l : Fin t) (k : κ) (j : Fin (t+1) × ι) :
    (chainBase (t := t) P T D G).toMatrix' (.inr (.inl (l,k))) j =
      (if l.succ = j.1 then P.toMatrix' k j.2 else 0) -
        (if l.castSucc = j.1 then T.toMatrix' k j.2 else 0) := by
  rw [LinearMap.toMatrix'_apply]
  change P (stateRead l.succ (Pi.single j 1)) k - T (stateRead l.castSucc (Pi.single j 1)) k = _
  rw [chain_read_basis,chain_read_basis]

private theorem chain_base_head (k : η) (j : Fin (t+1) × ι) :
    (chainBase (t := t) P T D G).toMatrix' (.inr (.inr k)) j =
      if (0 : Fin (t+1)) = j.1 then G.toMatrix' k j.2 else 0 := by
  rw [LinearMap.toMatrix'_apply]
  change G (stateRead 0 (Pi.single j 1)) k = _
  exact chain_read_basis G 0 k j

private theorem chain_slope_primitive (l : Fin (t+1)) (k : κ) (j : Fin (t+1) × ι) :
    (chainSlope (t := t) (η := η) D).toMatrix' (.inl (l,k)) j =
      if l = j.1 then -D.toMatrix' k j.2 else 0 := by
  rw [LinearMap.toMatrix'_apply]
  change -D (stateRead l (Pi.single j 1)) k = _
  rw [chain_read_basis]
  by_cases h : l = j.1 <;> simp only [h,ite_true,ite_false,neg_zero]

private theorem chain_slope_fixed (i : (Fin t × κ) ⊕ η) (j : Fin (t+1) × ι) :
    (chainSlope (t := t) D).toMatrix' (.inr i) j = 0 := by
  rw [LinearMap.toMatrix'_apply]
  rfl

private theorem liftedRead_toMatrix {F ρ : Type*} [Field F] (A : Matrix ρ ι F) :
    A.mulVecLin.toMatrix' = A := LinearMap.toMatrix'_toLin' A

/-- The polynomial chain pencil commutes with extension of the
ground field. All four constant reads extend entrywise. -/
theorem shiftedChainPencil_map_field {F : Type*} [Field F] (φ : K →+* F) :
    (shiftedChainPencil (t := t) P T D G).map (Polynomial.mapRingHom φ) =
      shiftedChainPencil (t := t) (P.toMatrix'.map φ).mulVecLin (T.toMatrix'.map φ).mulVecLin
        (D.toMatrix'.map φ).mulVecLin (G.toMatrix'.map φ).mulVecLin := by
  ext i j
  simp only [shiftedChainPencil,Matrix.map_apply,Matrix.of_apply,Polynomial.coe_mapRingHom,
    Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X]
  rcases i with ⟨l,k⟩ | (⟨l,k⟩ | k)
  · simp only [chain_base_primitive,chain_slope_primitive,liftedRead_toMatrix,Matrix.map_apply]
    by_cases h : l = j.1 <;> simp [h]
  · simp only [chain_base_shift,chain_slope_fixed,liftedRead_toMatrix,Matrix.map_apply]
    by_cases h : l.succ = j.1 <;> by_cases k' : l.castSucc = j.1 <;> simp [h,k']
  · simp only [chain_base_head,chain_slope_fixed,liftedRead_toMatrix,Matrix.map_apply]
    by_cases h : (0 : Fin (t+1)) = j.1 <;> simp [h]

variable [Fintype κ]

/-- The set of variable rows; both constant families are excluded. -/
@[expose] def shiftedChainVariableRows : Finset (ChainPencilRow t κ η) :=
  Finset.univ.map ⟨Sum.inl,Sum.inl_injective⟩

theorem shiftedChainPencil_affine [DecidableEq κ] [DecidableEq η] (i : ChainPencilRow t κ η) (j : Fin (t+1) × ι) :
    (shiftedChainPencil (t := t) P T D G i j).natDegree ≤
      if i ∈ shiftedChainVariableRows (t := t) (κ := κ) (η := η) then 1 else 0 := by
  classical
  rcases i with q | q
  · have h : Sum.inl q ∈ shiftedChainVariableRows (t := t) (κ := κ) (η := η) :=
      Finset.mem_map.mpr ⟨q,Finset.mem_univ _,rfl⟩
    simp only [h,ite_true]
    change (C _ + X*C _).natDegree ≤ 1
    exact (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_mul_C_le _ _).trans natDegree_X_le))
  · have h : Sum.inr q ∉ shiftedChainVariableRows (t := t) (κ := κ) (η := η) := by
      intro h
      obtain ⟨_,_,eq⟩ := Finset.mem_map.mp h
      cases eq
    have z : (chainSlope (t := t) D).toMatrix' (.inr q) j = 0 := by
      rw [LinearMap.toMatrix'_apply]
      rfl
    simp only [h,ite_false,shiftedChainPencil,Matrix.of_apply,z,C_0,mul_zero,add_zero,natDegree_C,le_refl]

private def chainLeadingMap : (Fin (t+1) × ι → K) →ₗ[K] (ChainPencilRow t κ η → K) :=
  LinearMap.pi fun i =>
    match i with
    | .inl q => (LinearMap.proj (.inl q)).comp (chainSlope (t := t) (η := η) D)
    | .inr q => (LinearMap.proj (.inr q)).comp (chainBase (t := t) P T D G)

/-- The infinity specialization drops the clock only from the primitive
rows. Both constant families are unchanged, including the head read. -/
theorem shiftedChainPencil_leading_iff [DecidableEq κ] [DecidableEq η]
    (r : Fin (t+1) → ι → K) :
    (fun j : Fin (t+1) × ι => r j.1 j.2) ∈
      (affineLeading (shiftedChainPencil (t := t) P T D G) shiftedChainVariableRows).mulVecLin.ker ↔
    (∀ i : Fin (t+1), D (r i) = 0) ∧ chainShiftRows P T t r = 0 ∧ G (r 0) = 0 := by
  let A := chainLeadingMap (t := t) P T D G
  have eq : affineLeading (shiftedChainPencil (t := t) P T D G) shiftedChainVariableRows =
      A.toMatrix' := by
    ext i j
    rcases i with q | q
    · have h : Sum.inl q ∈ shiftedChainVariableRows (t := t) (κ := κ) (η := η) :=
        Finset.mem_map.mpr ⟨q,Finset.mem_univ _,rfl⟩
      change (C ((chainBase (t := t) P T D G).toMatrix' (.inl q) j) +
        X*C ((chainSlope (t := t) (η := η) D).toMatrix' (.inl q) j)).coeff
          (if Sum.inl q ∈ shiftedChainVariableRows (t := t) (κ := κ) (η := η) then 1 else 0) = A.toMatrix' (.inl q) j
      have b : A.toMatrix' (.inl q) j = (chainSlope (t := t) (η := η) D).toMatrix' (.inl q) j := by
        rw [LinearMap.toMatrix'_apply,LinearMap.toMatrix'_apply]
        rfl
      simp only [h,ite_true,coeff_add,coeff_C_succ,coeff_X_mul,coeff_C_zero,zero_add,b]
    · have h : Sum.inr q ∉ shiftedChainVariableRows (t := t) (κ := κ) (η := η) := by
        intro h
        obtain ⟨_,_,eq⟩ := Finset.mem_map.mp h
        cases eq
      change (C ((chainBase (t := t) P T D G).toMatrix' (.inr q) j) +
        X*C ((chainSlope (t := t) (η := η) D).toMatrix' (.inr q) j)).coeff
          (if Sum.inr q ∈ shiftedChainVariableRows (t := t) (κ := κ) (η := η) then 1 else 0) = A.toMatrix' (.inr q) j
      have b : A.toMatrix' (.inr q) j = (chainBase (t := t) P T D G).toMatrix' (.inr q) j := by
        rw [LinearMap.toMatrix'_apply,LinearMap.toMatrix'_apply]
        rfl
      simp only [h,ite_false,coeff_add,coeff_C_zero,coeff_X_mul_zero,add_zero,b]
  rw [eq,LinearMap.mem_ker,Matrix.mulVecLin_apply,LinearMap.toMatrix'_mulVec]
  let v : Fin (t+1) × ι → K := fun j => r j.1 j.2
  change A v=0 ↔ _
  constructor
  · intro h
    refine ⟨fun i => funext fun k => ?_, ?_, ?_⟩
    · have e := congrFun h (.inl (i,k))
      change -D (r i) k=0 at e
      exact neg_eq_zero.mp e
    · exact funext fun i => funext fun k => congrFun h (.inr (.inl (i,k)))
    · exact funext fun k => congrFun h (.inr (.inr k))
  · rintro ⟨h,s,z⟩
    funext i
    rcases i with ⟨i,k⟩ | (⟨j,k⟩ | k)
    · change -D (r i) k=0
      rw [h,Pi.zero_apply,neg_zero]
    · exact congrFun (congrFun s j) k
    · exact congrFun z k

/-- The mixed-row degree budget applies to every selected square minor
of the actual shift/primitive/head layout. Only selected primitive rows
pay degree; the other two row families remain in the infinity matrix. -/
theorem shiftedChainPencil_minor_budget [Fintype η] [DecidableEq κ] [DecidableEq η]
    {ν : Type*} [Fintype ν] [DecidableEq ν] (samples : Finset K)
    (rows : ν → ChainPencilRow t κ η) (cols : ν ↪ Fin (t+1) × ι)
    (nonzero : ((shiftedChainPencil (t := t) P T D G).submatrix rows cols).det ≠ 0) :
    let A := shiftedChainPencil (t := t) P T D G
    let R := shiftedChainVariableRows (t := t) (κ := κ) (η := η)
    let loss := Fintype.card (Fin (t+1) × ι) - Fintype.card ν
    (∑ a ∈ samples, (Module.finrank K (A.map (evalRingHom a)).mulVecLin.ker - loss)) +
      (Module.finrank K (affineLeading A R).mulVecLin.ker - loss) ≤
      (Finset.univ.filter (fun i => rows i ∈ R)).card := by
  exact affine_subminor_sample_budget _ _ samples rows cols
    (shiftedChainPencil_affine P T D G) nonzero

end Read

/-- All constant reads can be prescribed simultaneously: use the head
read to choose the first state, then solve the shift rows successively. -/
theorem chainShiftAndHead_onto
    (P T : (ι → K) →ₗ[K] (κ → K)) (G : (ι → K) →ₗ[K] (η → K))
    (ontoP : Function.Surjective P) (ontoG : Function.Surjective G) :
    Function.Surjective (fun r : Fin (t+1) → ι → K => (chainShiftRows P T t r,G (r 0))) := by
  intro ⟨s,h⟩
  obtain ⟨u,hu⟩ := ontoG h
  obtain ⟨r,head,shift⟩ := chainShiftRows_lift P T ontoP t u s
  refine ⟨r,Prod.ext shift ?_⟩
  change G (r 0) = h
  rwa [head]

end RKResearch.Certified.Graded.Chronological
