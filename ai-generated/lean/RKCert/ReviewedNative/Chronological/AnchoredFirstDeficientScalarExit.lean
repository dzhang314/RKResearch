module

public import RKCert.ReviewedNative.Chronological.AnchoredRetainedScalarEdges
public import RKCert.ReviewedNative.Chronological.AnchoredSampledSuffix
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Push
import Lean.Elab.Tactic.Omega

public section

/-! # The first-deficient scalar suffix excludes the short entrance -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Module Polynomial Reverse

variable {K : Type*} [Field K] {d g : ℕ}

private theorem paid_power_columns_independent (P : ResidualBand K d g)
    (units : ∀ k : ℕ, 0<k → k≤d → (k:K)≠0) : LinearIndependent K P.powerColumn := by
  classical
  have fac (n : ℕ) (hn : n≤d) : (n.factorial:K)≠0 := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Nat.factorial_succ,Nat.cast_mul]
        exact mul_ne_zero (units _ (Nat.succ_pos _) hn) (ih (by omega))
  let M : Matrix (Fin (d+1)) (Fin (d+1)) K := Matrix.of P.h
  have inj : Function.Injective (fun v : Fin (d+1) → K => M *ᵥ v) :=
    Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.vecMul_injective_iff_isUnit.mp
      (Matrix.vecMul_injective_iff.mpr P.independent))
  have raw := Matrix.mulVec_injective_iff.mp inj
  let u (j : Fin (d+1)) : Kˣ := Units.mk0 (j.val.factorial:K) (fac j.val (by have := j.isLt; omega))
  have e : u • M.col=P.powerColumn := by
    funext j k
    rfl
  rw [← e]
  exact raw.units_smul u

private theorem polynomial_value_span_card {I J : Type*} [Fintype I] [Fintype J] (p : I → K[X]) (q : ℕ)
    (bound : ∀ i, (p i).natDegree≤q)
    (v : J → I → K) (independent : LinearIndependent K v) (a b : J → K)
    (rep : ∀ j, v j=b j • (fun i => (p i).eval (a j))) : Fintype.card J≤q+1 := by
  classical
  let coeff (k : Fin (q+1)) : I → K := fun i => (p i).coeff k.val
  let C := Submodule.span K (Set.range coeff)
  have contain : Submodule.span K (Set.range v)≤C := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    rw [rep]
    apply C.smul_mem
    have sum : (fun i => (p i).eval (a j))=∑ k ∈ Finset.range (q+1), (a j)^k • (fun i => (p i).coeff k) := by
      funext i
      rw [Finset.sum_apply]
      exact (eval_eq_sum_range' (by have := bound i; omega) (a j)).trans
        (Finset.sum_congr rfl fun k _ => by change _=a j^k*(p i).coeff k; ring)
    rw [sum]
    apply C.sum_mem
    intro k hk
    exact C.smul_mem _ (Submodule.subset_span ⟨⟨k,Finset.mem_range.mp hk⟩,rfl⟩)
  exact (finrank_span_eq_card independent).symm.trans_le ((Submodule.finrank_mono contain).trans
    ((finrank_range_le_card coeff).trans_eq (Fintype.card_fin _)))

set_option maxHeartbeats 3500000

/-- Once the paid actual edges are retained with a detecting
predecessor head, the shared physical suffix fills in the remaining
rows and contradicts independence of the genuine paid columns. -/
theorem ResidualBand.retained_scalar_suffix_contradiction
    (P : ResidualBand K d g) (anchor : P.x 0=0)
    (origin : ∀ w∈P.W, w 0=0) (units : ∀ k : ℕ, 0<k → k≤d → (k:K)≠0)
    (top : P.TopPaid) (tri : ∀ i j, i.val<j.val → P.B i j=0)
    {h c m q : ℕ} (h₀ : 0<h) (hc : h≤c) (cn : c≤d+1) (mD : m≤d)
    (see : ∀ w∈P.W, (∀ i : Fin (d+1), i.val<h → w i=0) → w=0)
    (p : PhysicalPrefix (d+1) c → K[X]) (μ : K) (R : Finset ℕ)
    (μ₀ : μ≠0) (q₂ : 2≤q) (size : q+3≤R.card)
    (deg : ∀ k, (p k).natDegree≤q)
    (head : ∀ k, k.val.val<h → (p k).natDegree+2≤q)
    (edge :
      let F := PhysicalPrefix (d+1) c
      let raw (j : ℕ) : F → K := if hj : j≤d then fun k => P.powerColumn ⟨j,by omega⟩ k.val else 0
      let eval (a : ℕ) : F → K := fun k => (p k).eval (a:K)
      let ratio (a : ℕ) : K := μ*(a:K)/((a+q:ℕ):K)
      ∀ j∈R, 2≤j ∧ j<m ∧ ∃ u v w : K, u≠0 ∧ v≠0 ∧ w≠0 ∧
        ratio j≠0 ∧ ratio (j+1)≠0 ∧ v=ratio j*u ∧ w=ratio (j+1)*v ∧
        raw j=v • eval (j+1) ∧ raw (j+1)=w • eval (j+2) ∧
        ∀ k : F, k.val.val<h → raw (j-1) k=u*eval j k) : False := by
  classical
  let I := PhysicalPrefix (d+1) (d+1)
  let F := PhysicalPrefix (d+1) c
  let J := PhysicalPrefix (d+1) h
  let W := prefixErrors P.W (d+1)
  let B : Matrix I I K := P.primitiveMatrix.submatrix Subtype.val Subtype.val
  let x : I → K := fun k => P.x k.val
  let cast (j : ℕ) := ((j+1:ℕ):K)
  let S := R.image cast
  let j := physicalPrefixInclusion (n := d+1) cn
  let hf := physicalPrefixInclusion (n := d+1) hc
  let f := physicalPrefixInclusion (n := d+1) (hc.trans cn)
  have visible : Disjoint W (physicalPrefixRestriction (hc.trans cn)).ker := by
    apply Submodule.disjoint_def.mpr
    rintro z ⟨w,hw,rfl⟩ wz
    have hw0 : w=0 := see w hw (fun k hk => by
      by_cases zk : k=0
      · exact zk ▸ origin w hw
      · have k₀ : 0<k.val := Nat.pos_of_ne_zero (fun z => zk (Fin.ext (by simpa only [Fin.val_zero] using z)))
        exact congrFun (LinearMap.mem_ker.mp wz) (⟨k,k₀,hk⟩ : J))
    subst w
    rfl
  obtain ⟨E,_,exactOn,_⟩ := exists_physicalPrefix_error_lift P.W (hc.trans cn) visible
  have bl (k l : I) (lt : k.val.val<l.val.val) : B k l=0 := tri k.val l.val lt
  have inBand (j : ℕ) (hj : j∈R) : 2≤j ∧ j<m := ⟨(edge j hj).1,(edge j hj).2.1⟩
  have rangeInject : Set.InjOn cast (R : Set ℕ) := by
    intro i hi j hj e
    have ide := (inBand i hi).2
    have jde := (inBand j hj).2
    have e0 : (i:K)=(j:K) := add_right_cancel (by
      simpa only [cast,Nat.cast_add,Nat.cast_one] using e : (i:K)+1=(j:K)+1)
    have imposs (a b : ℕ) (lt : a<b) (bd : b<m) (eq : (a:K)=(b:K)) : False := by
      apply units (b-a) (by omega) (by omega)
      rw [Nat.cast_sub lt.le,eq,sub_self]
    exact le_antisymm (le_of_not_gt fun h => imposs j i h ide e0.symm)
      (le_of_not_gt fun h => imposs i j h jde e0)
  have sSize : q+3≤S.card := by
    change q+3≤(R.image cast).card
    rwa [Finset.card_image_of_injOn rangeInject]
  have find (a : K) (ha : a∈S) : ∃ j∈R, cast j=a := Finset.mem_image.mp ha
  choose j0 jMem jCast using find
  let Raw (j : ℕ) : I → K := if hj : j≤d then fun k => P.powerColumn ⟨j,by omega⟩ k.val else 0
  let Ratio (j : ℕ) : K := μ*(j:K)/((j+q:ℕ):K)
  have denom {j : ℕ} (nonzero : Ratio j≠0) : ((j+q:ℕ):K)≠0 := by
    intro zero
    apply nonzero
    change μ*(j:K)/((j+q:ℕ):K)=0
    rw [zero,div_zero]
  have pack (a : K) (ha : a∈S) : ∃ b u v : K, b≠0 ∧ u≠0 ∧ v≠0 ∧
      Ratio (j0 a ha)≠0 ∧ Ratio (j0 a ha+1)≠0 ∧
      u=Ratio (j0 a ha)*b ∧ v=Ratio (j0 a ha+1)*u ∧
      (∀ k : F, Raw (j0 a ha) (j k)=u*(p k).eval a ∧
        Raw (j0 a ha+1) (j k)=v*(p k).eval (a+1)) ∧
      ∀ k : J, Raw (j0 a ha-1) (f k)=b*(p (hf k)).eval (a-1) := by
    let k := j0 a ha
    have kBd := inBand k (jMem a ha)
    obtain ⟨_,_,b,u,v,b0,u0,v0,r0,r1,rat0,rat1,cur,next,prev⟩ := edge k (jMem a ha)
    refine ⟨b,u,v,b0,u0,v0,r0,r1,rat0,rat1,?_,?_⟩
    · intro z
      have kd : k≤d := by omega
      have ks : k+1≤d := by omega
      have hCur := congrFun cur z
      have hNext := congrFun next z
      have pCur : Raw k (j z)=u*(p z).eval ((k+1:ℕ):K) := by
        dsimp only [Raw]
        rw [dite_eq_left kd]
        change P.powerColumn ⟨k,by omega⟩ z.val=_
        simpa only [dite_eq_left kd,Pi.smul_apply,smul_eq_mul] using hCur
      have pNext : Raw (k+1) (j z)=v*(p z).eval ((k+2:ℕ):K) := by
        dsimp only [Raw]
        rw [dite_eq_left ks]
        change P.powerColumn ⟨k+1,by omega⟩ z.val=_
        simpa only [dite_eq_left ks,Pi.smul_apply,smul_eq_mul] using hNext
      have aCur : ((k+1:ℕ):K)=a := jCast a ha
      have aNext : ((k+2:ℕ):K)=a+1 := by
        rw [← aCur,show k+2=k+1+1 by omega,Nat.cast_add,Nat.cast_one]
      exact ⟨by simpa only [aCur] using pCur,by simpa only [aNext] using pNext⟩
    · intro z
      have hPrev := prev (hf z) z.property.2
      have kp : k-1≤d := by omega
      have aPrev : (k:K)=a-1 := by
        apply eq_sub_iff_add_eq.mpr
        simpa only [cast,Nat.cast_add,Nat.cast_one] using jCast a ha
      change Raw (k-1) (f z)=b*(p (hf z)).eval (a-1)
      dsimp only [Raw]
      rw [dite_eq_left kp]
      change P.powerColumn ⟨k-1,by omega⟩ z.val=_
      have v : (hf z).val=z.val := rfl
      simpa only [dite_eq_left kp,aPrev,v] using hPrev
  choose b u v b0 u0 v0 r0 r1 rat0 rat1 aligned prev using pack
  let U (a : K) : I → K := if ha : a∈S then (u a ha)⁻¹ • Raw (j0 a ha) else 0
  let V (a : K) : I → K := if ha : a∈S then (v a ha)⁻¹ • Raw (j0 a ha+1) else 0
  let Z (a : K) : I → K := if ha : a∈S then (b a ha)⁻¹ • Raw (j0 a ha-1) else 0
  have data (a : K) (ha : a∈S) : (∀ i, U a (j i)=(p i).eval a ∧ V a (j i)=(p i).eval (a+1)) ∧
      ∀ k, Z a (f k)=(p (hf k)).eval (a-1) := by
    refine ⟨fun i => ?_,fun k => ?_⟩
    · obtain ⟨t0,t1⟩ := aligned a ha i
      constructor
      · dsimp only [U]
        rw [dite_eq_left ha,Pi.smul_apply,smul_eq_mul,t0,←mul_assoc,inv_mul_cancel₀ (u0 a ha),one_mul]
      · dsimp only [V]
        rw [dite_eq_left ha,Pi.smul_apply,smul_eq_mul,t1,←mul_assoc,inv_mul_cancel₀ (v0 a ha),one_mul]
    · dsimp only [Z]
      rw [dite_eq_left ha,Pi.smul_apply,smul_eq_mul,prev a ha k,←mul_assoc,inv_mul_cancel₀ (b0 a ha),one_mul]
  have jShift (a : K) (ha : a∈S) : ((j0 a ha:ℕ):K)=a-1 := by
    apply eq_sub_iff_add_eq.mpr
    simpa only [cast,Nat.cast_add,Nat.cast_one] using jCast a ha
  have stageData (a : K) (ha : a∈S) : 2≤j0 a ha ∧ j0 a ha<m := inBand _ (jMem a ha)
  have unitPaid (a : K) (ha : a∈S) : a≠0 ∧ a+(q:K)≠0 ∧ a-1≠0 := by
    let k := j0 a ha
    have kb := stageData a ha
    rw [← jCast a ha]
    refine ⟨units _ (by omega) (by omega),?_,?_⟩
    · change ((k+1:ℕ):K)+(q:K)≠0
      rw [← Nat.cast_add]
      exact denom (r1 a ha)
    · change ((k+1:ℕ):K)-1≠0
      rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
      exact units _ (by omega) (by omega)
  obtain ⟨_,originPow,clockPow,primitivePow⟩ := P.power_relations anchor origin units top
  let res : (Fin (d+1) → K) →ₗ[K] (I → K) := LinearMap.funLeft K K Subtype.val
  have rawEq {k : ℕ} (hk : k≤d) : Raw k=res (P.powerColumn ⟨k,by omega⟩) := dite_eq_left hk
  have physicalPrimitive (k : ℕ) (k₀ : 0<k) (kd : k≤d) :
      x*Raw k-((k+1:ℕ):K) • (B *ᵥ Raw k)∈W := by
    let i : Fin (d+1) := ⟨k,by omega⟩
    have z := primitivePow i
    have resZ := Submodule.mem_map_of_mem (f := res) (P.W.neg_mem z)
    have p0 : P.powerColumn i 0=0 := originPow i (by intro e; have q := congrArg Fin.val e; change k=0 at q; omega)
    have Bp : res (P.primitiveMatrix.mulVecLin (P.powerColumn i))=B *ᵥ res (P.powerColumn i) :=
      P.anchored_prefix_primitive_local tri (P.powerColumn i) p0
    have act : res (P.x*P.powerColumn i)=x*res (P.powerColumn i) := rfl
    change res (-(((k+1:ℕ):K) • P.primitiveMatrix.mulVecLin (P.powerColumn i)-P.x*P.powerColumn i))∈W at resZ
    rw [neg_sub,map_sub,map_smul,Bp,act] at resZ
    rw [rawEq kd]
    exact resZ
  have physicalClock (k : ℕ) (kd : k+1≤d) : Raw (k+1)-x*Raw k∈W := by
    let i : Fin d := ⟨k,by omega⟩
    have e := Submodule.mem_map_of_mem (f := res) (clockPow i)
    rw [map_sub] at e
    rw [rawEq kd,rawEq (show k≤d by omega)]
    exact e
  have constraints (a : K) (ha : a∈S) :
      x*U a-a • (B *ᵥ U a)∈W ∧ x*V a-(a+1) • (B *ᵥ V a)∈W ∧
       (μ*a) • V a-(a+(q:K)) • (x*U a)∈W ∧
       (μ*(a-1)) • U a-(a-1+(q:K)) • (x*Z a)∈W := by
    let k := j0 a ha
    have kb := stageData a ha
    have kd : k+1≤d := by omega
    have ac : ((k+1:ℕ):K)=a := jCast a ha
    have av : ((k+1+1:ℕ):K)=a+1 := by rw [Nat.cast_add,Nat.cast_one,ac]
    have pred : ((k-1:ℕ)+1)=k := Nat.sub_add_cancel (by omega)
    have ak : (k:K)=a-1 := jShift a ha
    have qnow : ((k+1+q:ℕ):K)=a+(q:K) := by rw [Nat.cast_add,ac]
    have qprev : ((k+q:ℕ):K)=a-1+(q:K) := by rw [Nat.cast_add,ak]
    have dnow : a+(q:K)≠0 := (unitPaid a ha).2.1
    have dprev : a-1+(q:K)≠0 := by
      rw [← qprev]
      exact denom (r0 a ha)
    rw [show U a=(u a ha)⁻¹ • Raw k from dite_eq_left ha,
      show V a=(v a ha)⁻¹ • Raw (k+1) from dite_eq_left ha,
      show Z a=(b a ha)⁻¹ • Raw (k-1) from dite_eq_left ha]
    have cU : x*((u a ha)⁻¹ • Raw k)=(u a ha)⁻¹ • (x*Raw k) := by
      funext i
      exact mul_left_comm _ _ _
    have cV : x*((v a ha)⁻¹ • Raw (k+1))=(v a ha)⁻¹ • (x*Raw (k+1)) := by
      funext i
      exact mul_left_comm _ _ _
    have cZ : x*((b a ha)⁻¹ • Raw (k-1))=(b a ha)⁻¹ • (x*Raw (k-1)) := by
      funext i
      exact mul_left_comm _ _ _
    rw [cU,cV,cZ]
    have vRat : v a ha=μ*a/(a+(q:K))*u a ha := by
      have e := rat1 a ha
      change v a ha=μ*((k+1:ℕ):K)/((k+1+q:ℕ):K)*u a ha at e
      rw [ac,qnow] at e
      exact e
    have uRat : u a ha=μ*(a-1)/(a-1+(q:K))*b a ha := by
      have e := rat0 a ha
      change u a ha=μ*(k:K)/((k+q:ℕ):K)*b a ha at e
      rw [ak,qprev] at e
      exact e
    have cv : μ*a*(v a ha)⁻¹=(a+(q:K))*(u a ha)⁻¹ := by
      apply mul_right_cancel₀ (mul_ne_zero (u0 a ha) (v0 a ha))
      calc
        _ = μ*a*u a ha := by field_simp [u0 a ha,v0 a ha]
        _ = _ := by rw [vRat]; field_simp [u0 a ha,dnow]
    have cu : μ*(a-1)*(u a ha)⁻¹=(a-1+(q:K))*(b a ha)⁻¹ := by
      apply mul_right_cancel₀ (mul_ne_zero (b0 a ha) (u0 a ha))
      calc
        _ = μ*(a-1)*b a ha := by field_simp [b0 a ha,u0 a ha]
        _ = _ := by rw [uRat]; field_simp [b0 a ha,dprev]
    refine ⟨?_,?_,?_,?_⟩
    · rw [Matrix.mulVec_smul,smul_comm a,← smul_sub]
      have e := physicalPrimitive k (by omega) (by omega)
      rw [ac] at e
      exact W.smul_mem _ e
    · rw [Matrix.mulVec_smul,smul_comm (a+1),← smul_sub]
      have e := physicalPrimitive (k+1) (by omega) kd
      rw [av] at e
      exact W.smul_mem _ e
    · rw [smul_smul,smul_smul,cv,← smul_sub]
      exact W.smul_mem _ (physicalClock k kd)
    · rw [smul_smul,smul_smul,cu,← smul_sub]
      have prevClock := physicalClock (k-1) (by omega)
      rw [pred] at prevClock
      exact W.smul_mem _ prevClock
  obtain ⟨r,bounded,read⟩ := physical_sampled_suffix_polynomial hc cn h₀ S q q₂ sSize unitPaid μ μ₀ B x W E
    p U V Z bl exactOn deg (fun k => head (hf k) k.property.2) data constraints
  let rAll (k : Fin (d+1)) : K[X] := if hk : 0<k.val then r ⟨k,hk,k.isLt⟩ else 0
  have allBound (k : Fin (d+1)) : (rAll k).natDegree≤q := by
    by_cases h : 0<k.val
    · simpa only [rAll,dite_eq_left h] using bounded (⟨k,h,k.isLt⟩ : I)
    · simp only [rAll,dite_eq_right h,natDegree_zero,Nat.zero_le]
  let ind (j : R) : Fin (d+1) := ⟨j.val,by have := (inBand j.val j.property).2; omega⟩
  have inj : Function.Injective ind := fun i j eq => Subtype.ext (congrArg Fin.val eq)
  have span : Fintype.card R≤q+1 := polynomial_value_span_card rAll q allBound (P.powerColumn ∘ ind)
    ((paid_power_columns_independent P units).comp ind inj) (fun j => cast j.val)
    (fun j => u (cast j.val) (Finset.mem_image.mpr ⟨j.val,j.property,rfl⟩)) (by
      intro a
      let ha : cast a.val∈S := Finset.mem_image.mpr ⟨a.val,a.property,rfl⟩
      have ij : j0 (cast a.val) ha=a.val := rangeInject (jMem _ _) a.property (jCast _ _)
      have d₀ := (inBand a.val a.property).1
      have d₁ : a.val≤d := by have := (inBand a.val a.property).2; omega
      funext k
      by_cases hk : k=0
      · subst k
        have z := originPow (ind a) (by intro z; have z := congrArg Fin.val z; change a.val=0 at z; omega)
        have r0 : rAll 0=0 := dite_eq_right (show ¬0<(0 : Fin (d+1)).val from by simp)
        change P.powerColumn (ind a) 0=u (cast a.val) ha*(rAll 0).eval (cast a.val)
        rw [z,r0,eval_zero,mul_zero]
      · have k₀ : 0<k.val := Nat.pos_of_ne_zero (fun z => hk (Fin.ext (by simpa only [Fin.val_zero] using z)))
        let kI : I := ⟨k,k₀,k.isLt⟩
        have x := (read (cast a.val) ha kI).1
        change (r kI).eval (cast a.val)=U (cast a.val) kI at x
        rw [show U (cast a.val)=(u (cast a.val) ha)⁻¹ • Raw (j0 (cast a.val) ha) from dite_eq_left ha,
          ij,rawEq d₁] at x
        change (r kI).eval (cast a.val)=(u (cast a.val) ha)⁻¹*P.powerColumn (ind a) k at x
        change P.powerColumn (ind a) k=u (cast a.val) ha*(rAll k).eval (cast a.val)
        rw [show rAll k=r kI from dite_eq_left k₀,x,←mul_assoc,mul_inv_cancel₀ (u0 _ _),one_mul])
  rw [Fintype.card_coe] at span
  omega

/-- Under the extended unit fallback or the guarded late-collision
budget, the first-deficient short entrance cannot occur at `g≥3`: its retained actual columns would
fit in the coefficient span of a single degree-`q` polynomial
profile through the entire physical suffix. -/
theorem ResidualBand.first_deficient_scalar_exit_of_collision_guard
    {κ η : Type*} [Fintype κ] [Fintype η] [DecidableEq κ] [DecidableEq η]
    (P : ResidualBand K d g) (anchor : P.x 0=0)
    (origin : ∀ w∈P.W, w 0=0) (units : ∀ k : ℕ, 0<k → k≤d → (k:K)≠0)
    (endUnit : ((d+1:ℕ):K)≠0)
    (top : P.TopPaid) (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 3≤g) (near : 2*g*g+5*g≤d+1)
    (G : (PhysicalPrefix (d+1) (g*g+5*g) → K) →ₗ[K] (η → K))
    (ontoG : Function.Surjective G)
    (L : ((PhysicalPrefix (d+1) (g*g+5*g) → K) ⧸ prefixErrors P.W (g*g+5*g)) ≃ₗ[K] (κ → K)) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T₀ (C₀ ⊓ annih P.W)
    let c := g*g+5*g
    let D := prefixPrimitive P.primitiveMatrix P.W c
    let T := prefixClock P.x P.W c
    let H := D.ker ⊓ T.ker
    ((∀ k : ℕ, 0<k → k≤2*(2*g*g+5*g-1) → (k:K)≠0) ∨ 4≤g ∨ 0<finrank K H) →
    IsCompl G.ker H → g≤rowIngress T₀ 0 (e (g-1)+1) (e g) := by
  classical
  intro T₀ C₀ e c D T H guard split
  by_contra! short
  obtain ⟨p,q,μ,R,μ₀,q₂,size,deg,head,edge⟩ := P.first_deficient_retained_scalar_edges_of_collision_guard anchor origin units
    endUnit top tri large near G ontoG L short split guard
  let h := g*g+3*g
  let m := 2*g*g+5*g-1
  have mD : m≤d := by dsimp only [m]; omega
  have lg : 2≤g := by omega
  have hc : h≤c := by dsimp only [h,c]; omega
  have cn : c≤d+1 := by
    dsimp only [c]
    have eq : g*g≤2*g*g := Nat.mul_le_mul_right g (by omega)
    omega
  have h₀ : 0<h := by
    dsimp only [h]
    have a : 0<g*g := Nat.mul_pos (by omega) (by omega)
    omega
  have see := (P.first_deficient_sample_geometry origin top tri lg near short).1
  exact P.retained_scalar_suffix_contradiction anchor origin units top tri h₀ hc cn mD see
    p μ R μ₀ q₂ size deg head edge

/-- Under the written paid unit range, the first-deficient short
entrance cannot occur at `g≥3`: its retained actual columns would
fit in the coefficient span of a single degree-`q` polynomial
profile through the entire physical suffix. -/
theorem ResidualBand.first_deficient_scalar_exit
    {κ η : Type*} [Fintype κ] [Fintype η] [DecidableEq κ] [DecidableEq η]
    (P : ResidualBand K d g) (anchor : P.x 0=0)
    (origin : ∀ w∈P.W, w 0=0) (units : ∀ k : ℕ, 0<k → k≤d → (k:K)≠0)
    (endUnit : ((d+1:ℕ):K)≠0)
    (sampleUnits : ∀ k : ℕ, 0<k → k≤2*(2*g*g+5*g-1) → (k:K)≠0)
    (top : P.TopPaid) (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 3≤g) (near : 2*g*g+5*g≤d+1)
    (G : (PhysicalPrefix (d+1) (g*g+5*g) → K) →ₗ[K] (η → K))
    (ontoG : Function.Surjective G)
    (L : ((PhysicalPrefix (d+1) (g*g+5*g) → K) ⧸ prefixErrors P.W (g*g+5*g)) ≃ₗ[K] (κ → K)) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T₀ (C₀ ⊓ annih P.W)
    let c := g*g+5*g
    let D := prefixPrimitive P.primitiveMatrix P.W c
    let T := prefixClock P.x P.W c
    let H := D.ker ⊓ T.ker
    IsCompl G.ker H → g≤rowIngress T₀ 0 (e (g-1)+1) (e g) := by
  intro T₀ C₀ e c D T H split
  exact P.first_deficient_scalar_exit_of_collision_guard anchor origin units endUnit top tri large near G ontoG L
    (Or.inl sampleUnits) split

/-- The first-deficient short entrance is impossible under the paid
unit guards, without a chosen guard or coordinates in the statement. -/
theorem ResidualBand.first_deficient_no_short_ingress_of_collision_guard
    (P : ResidualBand K d g) (anchor : P.x 0=0)
    (origin : ∀ w∈P.W, w 0=0) (units : ∀ k : ℕ, 0<k → k≤d → (k:K)≠0)
    (endUnit : ((d+1:ℕ):K)≠0)
    (top : P.TopPaid) (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 3≤g) (near : 2*g*g+5*g≤d+1) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T₀ (C₀ ⊓ annih P.W)
    let c := g*g+5*g
    let H := (prefixPrimitive P.primitiveMatrix P.W c).ker ⊓ (prefixClock P.x P.W c).ker
    ((∀ k : ℕ, 0<k → k≤2*(2*g*g+5*g-1) → (k:K)≠0) ∨ 4≤g ∨ 0<finrank K H) →
    g≤rowIngress T₀ 0 (e (g-1)+1) (e g) := by
  classical
  intro T₀ C₀ e c H guard
  let I := PhysicalPrefix (d+1) c
  let W := prefixErrors P.W c
  let D := prefixPrimitive P.primitiveMatrix P.W c
  let T := prefixClock P.x P.W c
  let L := (Module.finBasis K ((I → K) ⧸ W)).equivFun
  obtain ⟨V,hv⟩ := H.exists_isCompl
  let chart := (Module.finBasis K H).equivFun
  let G := chart.toLinearMap.comp (H.projectionOnto V hv)
  have ontoG : Function.Surjective G := chart.surjective.comp (Submodule.projectionOnto_surjective hv)
  have kerG : G.ker=V := by
    change (chart.toLinearMap.comp (H.projectionOnto V hv)).ker=V
    rw [LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr chart.injective),
      Submodule.ker_projectionOnto]
  apply P.first_deficient_scalar_exit_of_collision_guard anchor origin units endUnit top tri large near G ontoG L guard
  change IsCompl G.ker H
  rw [kerG]
  exact hv.symm


/-- The first-deficient short entrance is impossible under the paid
unit guards, without a chosen guard or coordinates in the statement. -/
theorem ResidualBand.first_deficient_no_short_ingress
    (P : ResidualBand K d g) (anchor : P.x 0=0)
    (origin : ∀ w∈P.W, w 0=0) (units : ∀ k : ℕ, 0<k → k≤d → (k:K)≠0)
    (endUnit : ((d+1:ℕ):K)≠0)
    (sampleUnits : ∀ k : ℕ, 0<k → k≤2*(2*g*g+5*g-1) → (k:K)≠0)
    (top : P.TopPaid) (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 3≤g) (near : 2*g*g+5*g≤d+1) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T₀ (C₀ ⊓ annih P.W)
    g≤rowIngress T₀ 0 (e (g-1)+1) (e g) := by
  intro T₀ C₀ e
  exact P.first_deficient_no_short_ingress_of_collision_guard anchor origin units endUnit top tri large near (Or.inl sampleUnits)

end RKResearch.Certified.Graded.Chronological
