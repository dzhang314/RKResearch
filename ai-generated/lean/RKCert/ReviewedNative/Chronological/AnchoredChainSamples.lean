module

public import RKCert.ReviewedNative.Chronological.OrdinaryPowerBank
public import RKCert.ReviewedNative.Chronological.AnchoredPencilEndpoint
public import RKCert.ReviewedNative.Chronological.ShiftedChainPencil
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Lean.Elab.Tactic.Omega

public section

/-! # Nonzero finite samples of the guarded chain from actual columns

Use the same quotient for the clock, primitive and constant reads.
Removing a joint-kernel vector from the first state changes neither
operator read. It cannot hide three consecutive actual powers through
the earlier prefix where all errors are visible. -/

namespace RKResearch.Certified.Graded.Chronological

open Module Matrix Polynomial
open scoped Matrix

variable {K : Type*} [Field K] {d g : ℕ} {κ η : Type*}

/-- The primitive restriction on an anchored full column is the literal
physical primitive, including before the sampled suffix. -/
theorem ResidualBand.anchored_prefix_primitive_local (P : ResidualBand K d g)
    (tri : ∀ i j, i.val < j.val → P.B i j=0)
    {c : ℕ} (v : Fin (d+1) → K) (head : v 0=0) :
    let I := PhysicalPrefix (d+1) c
    let B := P.primitiveMatrix.submatrix (Subtype.val : I → Fin (d+1))
      (Subtype.val : I → Fin (d+1))
    (fun i : I => P.primitiveMatrix.mulVecLin v i.val) = B.mulVecLin (fun i : I => v i.val) := by
  classical
  intro I B
  funext i
  change (∑ j, P.B i.val j*v j) = ∑ j : I, P.B i.val j.val*v j.val
  have off : (∑ j : {j : Fin (d+1) // ¬(0 < j.val ∧ j.val<c)}, P.B i.val j.val*v j.val)=0 := by
    apply Finset.sum_eq_zero
    intro j _
    by_cases h : j.val.val=0
    · rw [show j.val=0 from Fin.ext h,head,mul_zero]
    · have le : c ≤ j.val.val := by have := j.property; omega
      rw [tri _ _ (i.property.2.trans_le le),zero_mul]
  have sum := Fintype.sum_subtype_add_sum_subtype (fun j : Fin (d+1) => 0 < j.val ∧ j.val<c)
    (fun j => P.B i.val j*v j)
  rw [off,add_zero] at sum
  exact sum.symm

/-- Three consecutive positive powers cannot all vanish through
the detecting head, even when their reads omit the virtual origin. -/
theorem ResidualBand.power_no_three_physical_prefix (P : ResidualBand K d g)
    (anchor : P.x 0=0) (origin : ∀ w∈P.W, w 0=0)
    (units : ∀ k : ℕ, 0<k → k≤d → (k:K)≠0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0) {b c : ℕ} (bc : b≤c)
    (visible : ∀ w∈P.W, (∀ i : Fin (d+1), i.val<b → w i=0) → w=0)
    {s : ℕ} (start : 0<s) (bound : s+2≤d) :
    (∀ j : Fin 3, ∀ i : PhysicalPrefix (d+1) c, i.val.val<b →
      P.powerColumn ⟨s+j.val,by have := j.isLt; omega⟩ i.val=0) → False := by
  intro vanished
  obtain ⟨_,pos,_,_⟩ := P.power_relations anchor origin units top
  have all (i : Fin (d+1)) (hi : i.val < b) :
      P.powerColumn ⟨s,by omega⟩ i=0 ∧ P.powerColumn ⟨s+1,by omega⟩ i=0 ∧
      P.powerColumn ⟨s+2,by omega⟩ i=0 := by
    have read (j : Fin 3) : P.powerColumn ⟨s+j.val,by have := j.isLt; omega⟩ i=0 := by
      by_cases zero : i=0
      · subst i
        apply pos
        intro eq
        have z := congrArg Fin.val eq
        change s+j.val=0 at z
        omega
      · have live : 0 < i.val := by
          by_contra! nonpos
          exact zero (Fin.ext (le_antisymm nonpos (Nat.zero_le _)))
        exact vanished j ⟨i,live,hi.trans_le bc⟩ hi
    exact ⟨read 0,read ⟨1,by decide⟩,read ⟨2,by decide⟩⟩
  exact P.power_no_three anchor origin units top tri b visible (j := s) bound all

/-- Genuine positive powers on a physical prefix satisfy the
primitive read at their own paid parameter, and every available
advance has its literal quotient/clock equality. -/
theorem ResidualBand.physical_power_prefix_relations (P : ResidualBand K d g)
    (anchor : P.x 0=0) (origin : ∀ w∈P.W, w 0=0)
    (units : ∀ k : ℕ, 0<k → k≤d → (k:K)≠0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0) (c : ℕ) :
    let I := PhysicalPrefix (d+1) c
    let W := prefixErrors P.W c
    let B := prefixPrimitive P.primitiveMatrix P.W c
    let T := prefixClock P.x P.W c
    let raw (j : Fin (d+1)) : I → K := fun i => P.powerColumn j i.val
    (∀ j, j≠0 → T (raw j)=((j.val+1:ℕ):K) • B (raw j)) ∧
    (∀ i : Fin d, W.mkQ (raw i.succ)=T (raw i.castSucc)) := by
  intro I W B T raw
  let ρ : (Fin (d+1) → K) →ₗ[K] (I → K) := LinearMap.funLeft K K Subtype.val
  let M := P.primitiveMatrix.submatrix (Subtype.val : I → Fin (d+1))
    (Subtype.val : I → Fin (d+1))
  obtain ⟨_,pos,clk,pr⟩ := P.power_relations anchor origin units top
  constructor
  · intro j positive
    have h := Submodule.mem_map_of_mem (f := ρ) (pr j)
    have z := (Submodule.Quotient.mk_eq_zero W).mpr h
    change W.mkQ (ρ ((((j.val+1:ℕ):K) •
      P.primitiveMatrix.mulVecLin (P.powerColumn j))-P.x*P.powerColumn j))=0 at z
    have loc : ρ (P.primitiveMatrix.mulVecLin (P.powerColumn j))=M.mulVecLin (raw j) :=
      P.anchored_prefix_primitive_local tri _ (pos _ positive)
    rw [map_sub,map_smul,loc,map_sub,map_smul,sub_eq_zero] at z
    exact z.symm
  · intro i
    have e := (Submodule.Quotient.mk_eq_zero W).mpr
      (Submodule.mem_map_of_mem (f := ρ) (clk i))
    change W.mkQ (ρ (P.powerColumn i.succ-P.x*P.powerColumn i.castSucc))=0 at e
    rw [map_sub,map_sub,sub_eq_zero] at e
    exact e

/-- Guard only the initial state of the literal shifted tuple.
The returned tuple is allowed to be zero; a consumer may use
its actual predecessor instead of a three-state argument. -/
theorem ResidualBand.actual_guarded_chain_sample_data (P : ResidualBand K d g)
    (anchor : P.x 0=0) (origin : ∀ w∈P.W, w 0=0)
    (units : ∀ k : ℕ, 0<k → k≤d → (k:K) ≠ 0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0) {c : ℕ}
    (G : (PhysicalPrefix (d+1) c → K) →ₗ[K] (η → K))
    {s t : ℕ} (start : 0<s) (endCol : s+t≤d) :
    let I := PhysicalPrefix (d+1) c
    let W := prefixErrors P.W c
    let B := prefixPrimitive P.primitiveMatrix P.W c
    let T := prefixClock P.x P.W c
    let H : Submodule K (I → K) := B.ker ⊓ T.ker
    let raw (i : Fin (t+1)) : I → K := fun k =>
      P.powerColumn ⟨s+i.val,by have := i.isLt; omega⟩ k.val
    (G.ker ⊔ H = ⊤) →
    ∃ r : Fin (t+1) → I → K,
      (∀ i : Fin (t+1), T (r i) = (((s+1 : ℕ):K)+(i.val:K)) • B (r i)) ∧
      chainShiftRows W.mkQ T t r=0 ∧ G (r 0)=0 ∧
      (∀ i, i≠0 → r i=raw i) ∧ ∃ z∈H, r 0+z=raw 0 := by
  classical
  intro I W B T H raw cover
  let j (i : Fin (t+1)) : Fin (d+1) := ⟨s+i.val,by have := i.isLt; omega⟩
  have ⟨pr,step⟩ := P.physical_power_prefix_relations anchor origin units top tri c
  have localP (i : Fin (t+1)) :
      T (raw i) = (((s+1 : ℕ):K)+(i.val:K)) • B (raw i) := by
    have nz : j i≠0 := fun eq => (Nat.ne_of_gt (by dsimp [j]; omega)) (congrArg Fin.val eq)
    have sc : (((j i).val+1 : ℕ):K)=(((s+1 : ℕ):K)+(i.val:K)) := by
      change ((s+i.val+1:ℕ):K) = ((s+1:ℕ):K)+ (i.val:K)
      simp only [Nat.cast_add,Nat.cast_one]
      ring
    exact sc ▸ pr (j i) nz
  have localX (i : Fin t) : W.mkQ (raw i.succ)=T (raw i.castSucc) := by
    let k : Fin d := ⟨s+i.val,by have := i.isLt; omega⟩
    exact step k
  obtain ⟨u,hu,z,hz,eq⟩ := Submodule.mem_sup.mp (cover.ge (Submodule.mem_top (x := raw 0)))
  let r (i : Fin (t+1)) := if i=0 then u else raw i
  have r0 : r 0=u := by simp [r]
  have same (i : Fin (t+1)) : B (r i)=B (raw i) ∧ T (r i)=T (raw i) := by
    by_cases h : i=0
    · subst i
      rw [r0,←eq,map_add,map_add,LinearMap.mem_ker.mp hz.1,LinearMap.mem_ker.mp hz.2,add_zero,add_zero]
      exact ⟨rfl,rfl⟩
    · simp [r,h]
  refine ⟨r,?_,?_,?_,?_,?_⟩
  · intro i
    rw [(same i).1,(same i).2,localP]
  · funext i
    change W.mkQ (r i.succ)-T (r i.castSucc)=0
    have q : r i.succ = raw i.succ := by simp [r,Fin.succ_ne_zero]
    rw [q,(same i.castSucc).2,localX,sub_self]
  · rw [r0]
    exact LinearMap.mem_ker.mp hu
  · intro i hi
    exact ite_eq_right hi
  · exact ⟨z,hz,by rw [r0,eq]⟩

/-- Consecutive genuine inputs give a nonzero guarded sample.
The returned tuple retains every literal later power and changes
only the initial power by the stated joint-kernel vector. -/
theorem ResidualBand.actual_chain_sample_with_later_reads (P : ResidualBand K d g)
    (anchor : P.x 0=0) (origin : ∀ w∈P.W, w 0=0)
    (units : ∀ k : ℕ, 0<k → k≤d → (k:K) ≠ 0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0) {b c : ℕ} (bc : b≤c)
    (visible : ∀ w∈P.W, (∀ i : Fin (d+1), i.val<b → w i=0) → w=0)
    (G : (PhysicalPrefix (d+1) c → K) →ₗ[K] (η → K))
    {s t : ℕ} (start : 0<s) (three : 2≤t) (endCol : s+t≤d) :
    let I := PhysicalPrefix (d+1) c
    let W := prefixErrors P.W c
    let B := prefixPrimitive P.primitiveMatrix P.W c
    let T := prefixClock P.x P.W c
    let H : Submodule K (I → K) := B.ker ⊓ T.ker
    let raw (i : Fin (t+1)) : I → K := fun k =>
      P.powerColumn ⟨s+i.val,by have := i.isLt; omega⟩ k.val
    (G.ker ⊔ H = ⊤) →
    (∀ z∈H, ∀ i : I, i.val.val<b → z i=0) →
    ∃ r : Fin (t+1) → I → K, r ≠ 0 ∧
      (∀ i : Fin (t+1), T (r i) = (((s+1 : ℕ):K)+(i.val:K)) • B (r i)) ∧
      chainShiftRows W.mkQ T t r=0 ∧ G (r 0)=0 ∧
      (∀ i, i≠0 → r i=raw i) ∧ ∃ z∈H, r 0+z=raw 0 := by
  intro I W B T H raw cover hides
  obtain ⟨r,pen,step,guard,later,z,hz,initial⟩ :=
    P.actual_guarded_chain_sample_data anchor origin units top tri G start endCol cover
  refine ⟨r,?_,pen,step,guard,later,z,hz,initial⟩
  intro zero
  have vanish (k : Fin (t+1)) (i : I) (hi : i.val.val<b) : raw k i=0 := by
    by_cases h : k=0
    · subst k
      have r0 : r 0=0 := congrFun zero 0
      have eq := congrFun initial i
      change r 0 i+z i=raw 0 i at eq
      rw [r0,Pi.zero_apply,hides z hz i hi,add_zero] at eq
      exact eq.symm
    · have qi : r k=0 := congrFun zero k
      rw [later k h] at qi
      exact congrFun qi i
  apply P.power_no_three_physical_prefix anchor origin units top tri bc visible start (by omega)
  intro j i hi
  exact vanish ⟨j.val,by have := j.isLt; omega⟩ i hi

/-- Consecutive genuine inputs give a nonzero solution at every
eligible sampled start, even after restricting only the first state.
The guard kernel plus the joint kernel need only span the space. -/
theorem ResidualBand.actual_chain_sample (P : ResidualBand K d g)
    (anchor : P.x 0=0) (origin : ∀ w∈P.W, w 0=0)
    (units : ∀ k : ℕ, 0<k → k≤d → (k:K) ≠ 0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0) {b c : ℕ} (bc : b≤c)
    (visible : ∀ w∈P.W, (∀ i : Fin (d+1), i.val<b → w i=0) → w=0)
    (G : (PhysicalPrefix (d+1) c → K) →ₗ[K] (η → K))
    {s t : ℕ} (start : 0<s) (three : 2≤t) (endCol : s+t≤d) :
    let I := PhysicalPrefix (d+1) c
    let W := prefixErrors P.W c
    let B := prefixPrimitive P.primitiveMatrix P.W c
    let T := prefixClock P.x P.W c
    let H : Submodule K (I → K) := B.ker ⊓ T.ker
    (G.ker ⊔ H = ⊤) →
    (∀ z∈H, ∀ i : I, i.val.val<b → z i=0) →
    ∃ r : Fin (t+1) → I → K, r ≠ 0 ∧
      (∀ i : Fin (t+1), T (r i) = (((s+1 : ℕ):K)+(i.val:K)) • B (r i)) ∧
      chainShiftRows W.mkQ T t r=0 ∧ G (r 0)=0 := by
  intro I W B T H cover hides
  obtain ⟨r,nz,pen,tr,guard,_,_⟩ := P.actual_chain_sample_with_later_reads anchor origin units top
    tri bc visible G start three endCol cover hides
  exact ⟨r,nz,pen,tr,guard⟩

/-- Actual nonzero finite kernel witnesses in the typed square-minor
setting. Any coordinates on the quotient may be used for the reads. -/
theorem ResidualBand.actual_chain_sample_nullity (P : ResidualBand K d g)
    (anchor : P.x 0=0) (origin : ∀ w∈P.W, w 0=0)
    (units : ∀ k : ℕ, 0<k → k≤d → (k:K) ≠ 0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0) {b c : ℕ} (bc : b≤c)
    (visible : ∀ w∈P.W, (∀ i : Fin (d+1), i.val<b → w i=0) → w=0)
    (G : (PhysicalPrefix (d+1) c → K) →ₗ[K] (η → K))
    (L : ((PhysicalPrefix (d+1) c → K) ⧸ prefixErrors P.W c) →ₗ[K] (κ → K))
    {s t : ℕ} (start : 0<s) (three : 2≤t) (endCol : s+t≤d) :
    let I := PhysicalPrefix (d+1) c
    let W := prefixErrors P.W c
    let B := prefixPrimitive P.primitiveMatrix P.W c
    let T := prefixClock P.x P.W c
    let H : Submodule K (I → K) := B.ker ⊓ T.ker
    (G.ker ⊔ H = ⊤) →
    (∀ z∈H, ∀ i : I, i.val.val<b → z i=0) →
    let A := shiftedChainPencil (t := t) (L.comp W.mkQ) (L.comp T) (L.comp B) G
    1 ≤ finrank K (A.map (evalRingHom (((s+1 : ℕ):K)))).mulVecLin.ker := by
  intro I W B T H cover hidden A
  obtain ⟨r,nz,paid,step,head⟩ :=
    P.actual_chain_sample anchor origin units top tri bc visible G start three endCol cover hidden
  have shift : chainShiftRows (L.comp W.mkQ) (L.comp T) t r=0 := by
    funext i k
    have z := congrFun step i
    change W.mkQ (r i.succ)-T (r i.castSucc)=0 at z
    change L (W.mkQ (r i.succ)) k-L (T (r i.castSucc)) k=0
    rw [sub_eq_zero.mp z,sub_self]
  have mem : (fun j : Fin (t+1) × I => r j.1 j.2) ∈
      (A.map (evalRingHom (((s+1 : ℕ):K)))).mulVecLin.ker := by
    apply (shiftedChainPencil_sample_iff (L.comp W.mkQ) (L.comp T) (L.comp B) G _ r).mpr
    refine ⟨fun i => ?_,shift,head⟩
    change L (T (r i)) = (((s+1 : ℕ):K)+(i.val:K)) • L (B (r i))
    rw [paid,map_smul]
  apply Nat.pos_of_ne_zero
  intro zero
  rw [Submodule.finrank_eq_zero.mp zero,Submodule.mem_bot] at mem
  exact nz (funext fun i => funext fun j => congrFun mem (i,j))

/-- The physical first-deficient head detects the full errors;
actual joint-kernel vectors are supported strictly after it. Both
facts therefore apply unchanged to a finite guarded sample. -/
theorem ResidualBand.first_deficient_sample_geometry (P : ResidualBand K d g)
    (origin : ∀ w∈P.W, w 0=0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 2≤g) (near : 2*g*g+5*g≤d+1) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (Reverse.annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T₀ (C₀ ⊓ Reverse.annih P.W)
    let b := g*g+3*g
    let c := g*g+5*g
    let I := PhysicalPrefix (d+1) c
    let B := prefixPrimitive P.primitiveMatrix P.W c
    let T := prefixClock P.x P.W c
    let H : Submodule K (I → K) := B.ker ⊓ T.ker
    rowIngress T₀ 0 (e (g-1)+1) (e g) < g →
    (∀ w∈P.W, (∀ i : Fin (d+1), i.val<b → w i=0) → w=0) ∧
      ∀ z∈H, ∀ i : I, i.val.val<b → z i=0 := by
  classical
  intro T₀ C₀ e b c I B T H short
  obtain ⟨_,head,_,_,_,read⟩ := P.first_deficient_block tri origin top large near short
  change e g+1 = b at head
  change ∀ w∈P.W, (∀ v∈rowPrefix K (d+1) (e g+1) ⊓ Reverse.annih P.primitiveSpace,
    row v (P.primitiveMatrix.mulVecLin w)=0) → w=0 at read
  rw [head] at read
  have visible (w : Fin (d+1) → K) (hw : w∈P.W)
      (h : ∀ i : Fin (d+1), i.val<b → w i=0) : w=0 := by
    apply read w hw
    intro v hv
    rw [row_apply]
    apply Finset.sum_eq_zero
    intro i _
    by_cases live : i.val<b
    · have z : P.primitiveMatrix.mulVecLin w i=0 := by
        change (∑ j, P.B i j*w j)=0
        apply Finset.sum_eq_zero
        intro j _
        by_cases inside : j.val<b
        · rw [h j inside,mul_zero]
        · rw [tri _ _ (live.trans_le (Nat.le_of_not_gt inside)),zero_mul]
      rw [z,mul_zero]
    · rw [mem_rowPrefix.mp hv.1 i live,zero_mul]
  let J := {i : Fin (d+1) // b ≤ i.val ∧ i.val<c}
  let D := (P.primitiveMatrix.submatrix (Subtype.val : J → Fin (d+1))
    (Subtype.val : J → Fin (d+1))).mulVecLin
  let f : J ↪ I :=
    ⟨fun i => ⟨i.val,by have := i.property.1; omega,i.property.2⟩,
      fun _ _ eq => Subtype.ext (congrArg (fun i : I => i.val) eq)⟩
  have ker : B.ker = D.ker.map (extendColumn f) :=
    (P.first_deficient_prefix_kernel tri origin top large near short).1
  have hidden (z : I → K) (hz : z∈H) (i : I) (hi : i.val.val<b) : z i=0 := by
    obtain ⟨v,_,rfl⟩ := ker ▸ hz.1
    change Function.extend f v 0 i=0
    have miss : ¬∃ j, f j=i := by
      rintro ⟨j,eq⟩
      have q : j.val = i.val := congrArg (fun i : I => i.val) eq
      exact (not_le_of_gt hi) (q ▸ j.property.1)
    rw [Function.extend_apply' _ _ _ miss,Pi.zero_apply]
  exact ⟨visible,hidden⟩

/-- In the first-deficient allocation the earlier physical prefix
provides visibility, and the entire joint kernel is supported after
it. Consequently every eligible start supplies a nonzero finite
sample of the actual guarded terminal pencil. -/
theorem ResidualBand.first_deficient_sample_nullity (P : ResidualBand K d g)
    (anchor : P.x 0=0) (origin : ∀ w∈P.W, w 0=0)
    (units : ∀ k : ℕ, 0<k → k≤d → (k:K) ≠ 0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 2≤g) (near : 2*g*g+5*g≤d+1)
    (G : (PhysicalPrefix (d+1) (g*g+5*g) → K) →ₗ[K] (η → K))
    (L : ((PhysicalPrefix (d+1) (g*g+5*g) → K) ⧸ prefixErrors P.W (g*g+5*g)) →ₗ[K] (κ → K))
    {s t : ℕ} (start : 0<s) (three : 2≤t) (endCol : s+t≤d) :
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
    G.ker ⊔ H = ⊤ →
    let A := shiftedChainPencil (t := t) (L.comp W.mkQ) (L.comp T) (L.comp B) G
    1 ≤ finrank K (A.map (evalRingHom (((s+1 : ℕ):K)))).mulVecLin.ker := by
  intro T₀ C₀ e c I W B T H short cover A
  let b := g*g+3*g
  have ⟨visible,support⟩ := P.first_deficient_sample_geometry origin top tri large near short
  exact P.actual_chain_sample_nullity anchor origin units top tri
    (show b≤c by dsimp only [b,c]; omega) visible G L start three endCol cover support

end RKResearch.Certified.Graded.Chronological
