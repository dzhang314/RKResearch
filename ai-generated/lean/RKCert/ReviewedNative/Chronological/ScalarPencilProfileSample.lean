module

public import RKCert.ReviewedNative.Chronological.RationalPencilDegree
public import RKCert.ReviewedNative.Chronological.ShiftedChainPencil
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Lean.Elab.Tactic.Omega

public section

/-! # Specialize the polynomial scalar pencil without rational evaluation -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Polynomial
open scoped BigOperators

variable {K I κ : Type*} [Field K] [Fintype I]

theorem polynomial_read_to_rational (A : Matrix κ I K) (r : I → K[X]) (i : κ) :
    rationalRead A (algebraMap K[X] (RatFunc K) ∘ r) i=
      algebraMap K[X] (RatFunc K) ((A.map C *ᵥ r) i) := by
  let ρ := algebraMap K[X] (RatFunc K)
  have same : (A.map C).map ρ=A.map (algebraMap K (RatFunc K)) := by
    ext k j
    exact RatFunc.algebraMap_C _
  have eq := RingHom.map_mulVec ρ (A.map C) r i
  rw [same] at eq
  exact eq.symm

theorem eval_polynomial_read (A : Matrix κ I K) (r : I → K[X]) (a : K) (i : κ) :
    ((A.map C *ᵥ r) i).eval a=(A *ᵥ (fun k => (r k).eval a)) i := by
  have same : (A.map C).map (evalRingHom a)=A := by
    ext k j
    exact eval_C
  have eq := RingHom.map_mulVec (evalRingHom a) (A.map C) r i
  rw [same] at eq
  exact eq

/-- An exact rational primitive pencil and its scalar transfer with
parameter numerator specialize along the genuine polynomial column.
The assertion is cleared, so specialization does not require a
field of characteristic zero, a denominator test, or rational
function evaluation at a pole. -/
theorem scalar_polynomial_profile_sample
    (Q T D : Matrix κ I K) (r : I → K[X]) (μ ε : K) :
    let ρ := algebraMap K[X] (RatFunc K)
    let u := ρ ∘ r
    u∈rationalPencilKernel T D 0 →
    ρ (X+C ε) • rationalRead D u=RatFunc.C μ • rationalRead Q (parameterShiftVec I (1:K) u) →
    ∀ a : K,
      let eval (b : K) : I → K := fun k => (r k).eval b
      T *ᵥ eval a=a • (D *ᵥ eval a) ∧
      (a+ε) • (D *ᵥ eval a)=μ • (Q *ᵥ eval (a+1)) := by
  intro ρ u pencil scalar a v
  let r' : I → K[X] := fun k => (r k).comp (X+1)
  have translate : parameterShiftVec I (1:K) u=ρ ∘ r' := by
    funext i
    rw [parameterShiftVec_apply]
    change parameterShift (1:K) (algebraMap K[X] (RatFunc K) (r i))=_
    rw [parameterShift_polynomial,map_one]
    rfl
  have pencilEq : rationalRead T u=(RatFunc.X : RatFunc K) • rationalRead D u := by
    simpa only [map_zero,add_zero] using (mem_rationalPencilKernel T D 0 u).mp pencil
  constructor
  · funext i
    have q := congrFun pencilEq i
    change rationalRead T u i=RatFunc.X*rationalRead D u i at q
    rw [polynomial_read_to_rational,polynomial_read_to_rational,← RatFunc.algebraMap_X,← map_mul] at q
    have p := (FaithfulSMul.algebraMap_injective K[X] (RatFunc K)) q
    have ev := congrArg (fun p : K[X] => p.eval a) p
    change (T *ᵥ v a) i=a*(D *ᵥ v a) i
    simpa only [eval_mul,eval_X,eval_polynomial_read] using ev
  · funext i
    rw [translate] at scalar
    have q := congrFun scalar i
    change ρ (X+C ε)*rationalRead D u i=RatFunc.C μ*rationalRead Q (ρ ∘ r') i at q
    have cm : RatFunc.C μ=ρ (C μ) := (RatFunc.algebraMap_C _).symm
    rw [polynomial_read_to_rational,polynomial_read_to_rational,cm,← map_mul,← map_mul] at q
    have p := (FaithfulSMul.algebraMap_injective K[X] (RatFunc K)) q
    have ev := congrArg (fun p : K[X] => p.eval a) p
    have rr : (fun k => (r' k).eval a) = v (a+1) := by
      funext k
      dsimp only [r',v]
      rw [eval_comp,eval_add,eval_X,eval_one]
    change (a+ε)*(D *ᵥ v a) i=μ*(Q *ᵥ v (a+1)) i
    simpa only [eval_mul,eval_add,eval_X,eval_C,eval_polynomial_read,rr] using ev

private theorem scalar_polynomial_profile_linear [DecidableEq I]
    (Q T D : (I → K) →ₗ[K] (κ → K)) (r : I → K[X]) (μ ε : K) :
    let ρ := algebraMap K[X] (RatFunc K)
    let u := ρ ∘ r
    u∈rationalPencilKernel T.toMatrix' D.toMatrix' 0 →
    ρ (X+C ε) • rationalRead D.toMatrix' u=
      RatFunc.C μ • rationalRead Q.toMatrix' (parameterShiftVec I (1:K) u) →
    ∀ s : K, let ev (b : K) : I → K := fun j => (r j).eval b
    T (ev s)=s • D (ev s) ∧ (s+ε) • D (ev s)=μ • Q (ev (s+1)) := by
  intro ρ u pen scalar s ev
  have ⟨pr,tr⟩ := scalar_polynomial_profile_sample Q.toMatrix' T.toMatrix' D.toMatrix' r μ ε pen scalar s
  change T.toMatrix' *ᵥ ev s=s • (D.toMatrix' *ᵥ ev s) at pr
  change (s+ε) • (D.toMatrix' *ᵥ ev s)=μ • (Q.toMatrix' *ᵥ ev (s+1)) at tr
  rw [LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec] at pr
  rw [LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec] at tr
  exact ⟨pr,tr⟩

theorem scalar_profile_eval_ne_zero (r : I → K[X])
    (bezout : ∃ p : I → K[X], ∑ j, p j*r j=1) (s : K) :
    (fun j => (r j).eval s)≠0 := by
  intro zero
  obtain ⟨b,e⟩ := bezout
  have z (j : I) : (evalRingHom s) (r j)=0 := congrFun zero j
  have e' := congrArg (evalRingHom s) e
  simp only [map_sum,map_mul,z,mul_zero,Finset.sum_const_zero,map_one] at e'
  exact zero_ne_one e'

/-- When the joint kernel vanishes, the last polynomial scale of
a guarded chain has a root at the parameter for which its
penultimate state has clock read zero. This needs no claim about
whether the penultimate state itself has a polynomial profile. -/
theorem scalar_polynomial_shift_last_factor
    {η : Type*} [DecidableEq I] {t : ℕ}
    (Q T D : (I → K) →ₗ[K] (κ → K)) (G : (I → K) →ₗ[K] (η → K))
    (r : I → K[X]) (μ ε : K) (ε₀ : ε≠0) (t₀ : 0<t)
    (dead : D.ker ⊓ T.ker=(⊥ : Submodule K (I → K)))
    (bezout : ∃ p : I → K[X], ∑ j, p j*r j=1) :
    let ρ := algebraMap K[X] (RatFunc K)
    let u := ρ ∘ r
    let A := shiftedChainPencil (t := t) Q T D G
    let a := 1-(t:K)
    u∈rationalPencilKernel T.toMatrix' D.toMatrix' 0 →
    ρ (X+C ε) • rationalRead D.toMatrix' u=
      RatFunc.C μ • rationalRead Q.toMatrix' (parameterShiftVec I (1:K) u) →
    ∀ (w : (Fin (t+1) × I) → K[X]) (s : K[X]),
    (ρ ∘ w)∈(A.map ρ).mulVecLin.ker →
    (∀ i, w (Fin.last t,i)=s*(r i).comp (X+C (t:K))) →
    X-C a∣s := by
  classical
  intro ρ u A a pen scalar w s rational literal
  let ev (b : K) (i : I) := (r i).eval b
  have step := scalar_polynomial_profile_linear Q T D r μ ε pen scalar 0
  have top : Q (ev 1)≠0 := by
    intro zero
    have tRead : T (ev 0)=0 := by
      have e := step.1
      change T (ev 0)= (0:K) • D (ev 0) at e
      rwa [zero_smul] at e
    have dRead : D (ev 0)=0 := by
      have e := step.2
      change ((0:K)+ε) • D (ev 0)=μ • Q (ev (0+1)) at e
      rw [zero_add,zero_add,zero,smul_zero] at e
      exact (smul_eq_zero.mp e).resolve_left ε₀
    have nz := scalar_profile_eval_ne_zero r bezout 0
    apply nz
    have inside : ev 0∈D.ker ⊓ T.ker := ⟨LinearMap.mem_ker.mpr dRead,LinearMap.mem_ker.mpr tRead⟩
    rwa [dead,Submodule.mem_bot] at inside
  have eq : A.mulVecLin w=0 := by
    funext i
    apply (FaithfulSMul.algebraMap_injective K[X] (RatFunc K))
    calc
      ρ (A.mulVecLin w i) = (A.map ρ).mulVecLin (ρ ∘ w) i := RingHom.map_mulVec ρ A w i
      _ = ρ 0 := by rw [LinearMap.mem_ker.mp rational,Pi.zero_apply,map_zero]
  let v (i : Fin (t+1)) (j : I) := (w (i,j)).eval a
  have inSample : (fun j : Fin (t+1) × I => v j.1 j.2)∈(A.map (evalRingHom a)).mulVecLin.ker := by
    apply LinearMap.mem_ker.mpr
    funext i
    calc
      _ = (A.mulVecLin w i).eval a := (RingHom.map_mulVec (evalRingHom a) A w i).symm
      _ = 0 := by rw [eq,Pi.zero_apply,eval_zero]
  obtain ⟨prim,shift,_⟩ := (shiftedChainPencil_sample_iff Q T D G a v).mp inSample
  let i : Fin t := ⟨t-1,by omega⟩
  have last : i.succ=Fin.last t := Fin.ext (Nat.sub_add_cancel t₀)
  have atZero : a+(i.val:K)=0 := by
    change 1-(t:K)+((t-1:ℕ):K)=0
    rw [Nat.cast_sub t₀,Nat.cast_one]
    ring
  have middle : T (v i.castSucc)=0 := by
    have read := prim i.castSucc
    change T (v i.castSucc)=(a+(i.val:K)) • D (v i.castSucc) at read
    rwa [atZero,zero_smul] at read
  have lastZero : Q (v (Fin.last t))=0 := by
    have e := congrFun shift i
    change Q (v i.succ)-T (v i.castSucc)=0 at e
    rwa [last,middle,sub_zero] at e
  have tail : v (Fin.last t)=s.eval a • ev 1 := by
    funext j
    change (w (Fin.last t,j)).eval a=s.eval a*(r j).eval 1
    rw [literal,eval_mul,eval_comp,eval_add,eval_X,eval_C,show a+(t:K)=1 by dsimp only [a]; ring]
  rw [tail,map_smul] at lastZero
  exact dvd_iff_isRoot.mpr ((smul_eq_zero.mp lastZero).resolve_right top)

private def scalarFrameWeight (μ ε a : K) : ℕ → K
  | 0 => 1
  | j+1 => (μ*(a+(j:K))/(a+(j:K)+ε))*scalarFrameWeight μ ε a j

/-- A primitive polynomial profile supplies an actual nonzero
model for a finite guarded chain whenever its scalar ratios are
paid. The guard can alter only the initial state by a vector in
the joint primitive/clock kernel; all later states are literal. -/
theorem scalar_polynomial_guarded_sample
    {η : Type*} [DecidableEq I] {t : ℕ}
    (Q T D : (I → K) →ₗ[K] (κ → K)) (G : (I → K) →ₗ[K] (η → K))
    (r : I → K[X]) (μ ε a : K) (μ₀ : μ≠0) (t₀ : 0<t)
    (paid : ∀ i : Fin t, a+(i.val:K)≠0 ∧ a+(i.val:K)+ε≠0)
    (bezout : ∃ p : I → K[X], ∑ k, p k*r k=1) :
    let ρ := algebraMap K[X] (RatFunc K)
    let u := ρ ∘ r
    let H := D.ker ⊓ T.ker
    let A := shiftedChainPencil (t := t) Q T D G
    u∈rationalPencilKernel T.toMatrix' D.toMatrix' 0 →
    ρ (X+C ε) • rationalRead D.toMatrix' u=
      RatFunc.C μ • rationalRead Q.toMatrix' (parameterShiftVec I (1:K) u) →
    G.ker ⊔ H=⊤ →
    let ev (s : K) : I → K := fun k => (r k).eval s
    ∃ (v : Fin (t+1) → I → K) (w : Fin (t+1) → K) (z : I → K),
      z∈H ∧ v≠0 ∧ (fun j : Fin (t+1) × I => v j.1 j.2)∈(A.map (evalRingHom a)).mulVecLin.ker ∧
      w 0=1 ∧ v 0+z=ev a ∧
      (∀ i, w i≠0) ∧ (∀ i, i≠0 → v i=w i • ev (a+(i.val:K))) ∧
      ∀ i : Fin t, w i.succ=(μ*(a+(i.val:K))/(a+(i.val:K)+ε))*w i.castSucc := by
  classical
  intro ρ u H A pen scalar cover ev
  have eqs (s : K) : T (ev s)=s • D (ev s) ∧
      (s+ε) • D (ev s)=μ • Q (ev (s+1)) :=
    scalar_polynomial_profile_linear Q T D r μ ε pen scalar s
  have evNZ (s : K) : ev s≠0 := scalar_profile_eval_ne_zero r bezout s
  let v₀ (i : Fin (t+1)) := scalarFrameWeight μ ε a i.val • ev (a+(i.val:K))
  let w (i : Fin (t+1)) := scalarFrameWeight μ ε a i.val
  have wSelf (i : Fin t) : w i.succ=(μ*(a+(i.val:K))/(a+(i.val:K)+ε))*w i.castSucc := rfl
  have wNZ (k : ℕ) (hk : k≤t) : scalarFrameWeight μ ε a k≠0 := by
    induction k with
    | zero => exact one_ne_zero
    | succ k ih =>
        let i : Fin t := ⟨k,by omega⟩
        exact mul_ne_zero (div_ne_zero (mul_ne_zero μ₀ (paid i).1) (paid i).2) (ih (by omega))
  have raw0 : v₀ 0=ev a := by simp [v₀,scalarFrameWeight]
  have primitive (i : Fin (t+1)) : T (v₀ i)=(a+(i.val:K)) • D (v₀ i) := by
    rw [show v₀ i=w i • ev (a+(i.val:K)) from rfl,map_smul,map_smul,(eqs _).1,smul_comm]
  have edge (i : Fin t) : Q (v₀ i.succ)=T (v₀ i.castSucc) := by
    let s := a+(i.val:K)
    let q := μ*s/(s+ε)
    have sc : q • Q (ev (s+1))=T (ev s) := by
      rw [(eqs s).1]
      funext k
      change q*Q (ev (s+1)) k=s*D (ev s) k
      have e := congrFun ((eqs s).2) k
      change (s+ε)*D (ev s) k=μ*Q (ev (s+1)) k at e
      have den : s+ε≠0 := (paid i).2
      apply mul_left_cancel₀ den
      calc
        _ = s*(μ*Q (ev (s+1)) k) := by dsimp only [q]; field_simp [den]
        _ = s*((s+ε)*D (ev s) k) := by rw [e]
        _ = _ := by ring
    have idx : a+((i.succ.val:ℕ):K)=s+1 := by
      change a+((i.val+1:ℕ):K)=s+1
      rw [Nat.cast_add,Nat.cast_one,← add_assoc]
    change Q (w i.succ • ev (a+((i.succ.val:ℕ):K)))=T (w i.castSucc • ev s)
    rw [wSelf,idx,map_smul,map_smul]
    change (q*w i.castSucc) • Q (ev (s+1))=w i.castSucc • T (ev s)
    rw [mul_comm q,← smul_smul,sc]
  obtain ⟨v,vg,z,zh,eq⟩ := Submodule.mem_sup.mp (cover.ge (Submodule.mem_top (x := v₀ 0)))
  let V (i : Fin (t+1)) := if i=0 then v else v₀ i
  have v0 : V 0=v := ite_eq_left rfl
  have late (i : Fin (t+1)) (hi : i≠0) : V i=v₀ i := ite_eq_right hi
  have reads (i : Fin (t+1)) : D (V i)=D (v₀ i) ∧ T (V i)=T (v₀ i) := by
    by_cases hi : i=0
    · subst i
      rw [v0,← eq,map_add,map_add,LinearMap.mem_ker.mp zh.1,LinearMap.mem_ker.mp zh.2,add_zero,add_zero]
      exact ⟨rfl,rfl⟩
    · rw [late i hi]
      exact ⟨rfl,rfl⟩
  have nz : V≠0 := by
    intro all
    let k : Fin (t+1) := (⟨0,t₀⟩ : Fin t).succ
    have z : V k=0 := congrFun all k
    rw [late k (Fin.succ_ne_zero _)] at z
    exact evNZ _ ((smul_eq_zero.mp z).resolve_left (wNZ k.val (Nat.le_of_lt_succ k.isLt)))
  have mem : (fun j : Fin (t+1) × I => V j.1 j.2)∈(A.map (evalRingHom a)).mulVecLin.ker := by
    refine (shiftedChainPencil_sample_iff (t := t) Q T D G a V).mpr ⟨?_,?_,?_⟩
    · intro i
      rw [(reads i).1,(reads i).2]
      exact primitive i
    · funext i k
      change (Q (V i.succ)-T (V i.castSucc)) k=0
      rw [late _ (Fin.succ_ne_zero _),(reads i.castSucc).2,edge i,sub_self,Pi.zero_apply]
    · rw [v0]
      exact LinearMap.mem_ker.mp vg
  refine ⟨V,w,z,zh,nz,mem,rfl,?_,?_,late,wSelf⟩
  · rw [v0,eq,raw0]
  · exact fun i => wNZ i.val (Nat.le_of_lt_succ i.isLt)

/-- At a denominator collision, backward normalization gives a
nonzero kernel sample without dividing by the colliding value.
All states at or before the collision vanish, so the initial
state satisfies any linear guard. -/
theorem scalar_polynomial_collision_sample
    {η : Type*} [DecidableEq I] {t : ℕ}
    (Q T D : (I → K) →ₗ[K] (κ → K)) (G : (I → K) →ₗ[K] (η → K))
    (r : I → K[X]) (μ ε a : K) (μ₀ : μ≠0)
    (paid : ∀ i : Fin t, a+(i.val:K)≠0)
    (k : Fin t) (collision : a+(k.val:K)+ε=0)
    (bezout : ∃ p : I → K[X], ∑ j, p j*r j=1) :
    let ρ := algebraMap K[X] (RatFunc K)
    let u := ρ ∘ r
    let A := shiftedChainPencil (t := t) Q T D G
    u∈rationalPencilKernel T.toMatrix' D.toMatrix' 0 →
    ρ (X+C ε) • rationalRead D.toMatrix' u=
      RatFunc.C μ • rationalRead Q.toMatrix' (parameterShiftVec I (1:K) u) →
    ∃ v : Fin (t+1) → I → K, v≠0 ∧
      (fun j : Fin (t+1) × I => v j.1 j.2)∈(A.map (evalRingHom a)).mulVecLin.ker ∧
      ∀ i : Fin (t+1), i.val≤k.val → v i=0 := by
  classical
  intro ρ u A pen scalar
  let ev (s : K) : I → K := fun j => (r j).eval s
  have eqs (s : K) : T (ev s)=s • D (ev s) ∧
      (s+ε) • D (ev s)=μ • Q (ev (s+1)) :=
    scalar_polynomial_profile_linear Q T D r μ ε pen scalar s
  let fac (n : ℕ) := (a+(n:K)+ε)/(μ*(a+(n:K)))
  let w (i : Fin (t+1)) := ∏ n∈Finset.Ico i.val t, fac n
  let v (i : Fin (t+1)) := w i • ev (a+(i.val:K))
  have back (i : Fin t) : w i.castSucc=w i.succ*fac i.val := by
    change (∏ n∈Finset.Ico i.val t, fac n)=(∏ n∈Finset.Ico i.val.succ t, fac n)*fac i.val
    rw [Nat.Ico_succ_left_eq_erase_Ico]
    exact (Finset.prod_erase_mul _ fac (Finset.mem_Ico.mpr ⟨le_rfl,i.isLt⟩)).symm
  have fac0 : fac k.val=0 := by simp [fac,collision]
  have early (i : Fin (t+1)) (le : i.val≤k.val) : v i=0 := by
    have vanish : w i=0 := Finset.prod_eq_zero (Finset.mem_Ico.mpr ⟨le,k.isLt⟩) fac0
    change w i • ev (a+(i.val:K))=0
    rw [vanish,zero_smul]
  have nz : v≠0 := by
    intro all
    have h := congrFun all (Fin.last t)
    change w (Fin.last t) • ev (a+(t:K))=0 at h
    have wt : w (Fin.last t)=1 := by simp [w]
    rw [wt,one_smul] at h
    exact scalar_profile_eval_ne_zero r bezout _ h
  have primitive (i : Fin (t+1)) : T (v i)=(a+(i.val:K)) • D (v i) := by
    change T (w i • ev (a+(i.val:K)))=(a+(i.val:K)) • D (w i • ev (a+(i.val:K)))
    rw [map_smul,map_smul,(eqs _).1,smul_comm]
  have edge (i : Fin t) : Q (v i.succ)=T (v i.castSucc) := by
    let s := a+(i.val:K)
    have den : μ*s≠0 := mul_ne_zero μ₀ (paid i)
    have step : fac i.val • T (ev s)=Q (ev (s+1)) := by
      rw [(eqs s).1]
      funext j
      change ((s+ε)/(μ*s))*(s*D (ev s) j)=Q (ev (s+1)) j
      have eq := congrFun ((eqs s).2) j
      change (s+ε)*D (ev s) j=μ*Q (ev (s+1)) j at eq
      apply mul_left_cancel₀ den
      calc
        _ = s*((s+ε)*D (ev s) j) := by field_simp [den]
        _ = s*(μ*Q (ev (s+1)) j) := by rw [eq]
        _ = _ := by ring
    have idx : a+((i.succ.val:ℕ):K)=s+1 := by
      change a+((i.val+1:ℕ):K)=s+1
      rw [Nat.cast_add,Nat.cast_one,← add_assoc]
    change Q (w i.succ • ev (a+((i.succ.val:ℕ):K)))=T (w i.castSucc • ev s)
    rw [idx,back i,map_smul,map_smul,← smul_smul,step]
  refine ⟨v,nz,(shiftedChainPencil_sample_iff (t := t) Q T D G a v).mpr ⟨primitive,?_,?_⟩,early⟩
  · funext i j
    change (Q (v i.succ)-T (v i.castSucc)) j=0
    rw [edge i,sub_self,Pi.zero_apply]
  · rw [early 0 (Nat.zero_le _),map_zero]

end RKResearch.Certified.Graded.Chronological
