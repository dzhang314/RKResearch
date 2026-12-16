module

public import RKCert.ReviewedNative.Chronological.PolynomialNumeratorRootRun
public import RKCert.ReviewedNative.Chronological.ScalarPencilProfileSample
import Mathlib.Tactic.FieldSimp
import Lean.Elab.Tactic.Omega

public section

/-! # A paid scalar pencil's numerator divides the parameter -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Polynomial

variable {K I κ : Type*} [Field K] [Fintype I] [Fintype κ]

private theorem isCoprime_eval_other_ne_zero
    {a b : K[X]} (coprime : IsCoprime b a) (x : K) (zero : b.eval x=0) : a.eval x≠0 := by
  obtain ⟨u,v,h⟩ := coprime
  intro az
  have e := congrArg (evalRingHom x) h
  change (evalRingHom x) (u*b+v*a)=(evalRingHom x) 1 at e
  simp only [map_add,map_mul,map_one] at e
  change u.eval x*b.eval x+v.eval x*a.eval x=1 at e
  simp only [zero,az,mul_zero,add_zero] at e
  exact zero_ne_one e

set_option maxHeartbeats 2500000

omit [Fintype κ] in
/-- Clear a scalar translated transfer in polynomial coordinates,
without evaluating its rational multiplier at a pole. -/
theorem rational_scalar_transfer_polynomial_clear
    (Q T : Matrix κ I K) (r : I → K[X]) (m : RatFunc K) :
    let τ := algebraMap K[X] (RatFunc K)
    let u := τ ∘ r
    let rp (i : I) := (r i).comp (X+1)
    m • rationalRead Q (parameterShiftVec I (1:K) u)=rationalRead T u →
    m.denom • (T.map C *ᵥ r)=m.num • (Q.map C *ᵥ rp) := by
  intro τ u rp transfer
  let a := m.denom
  let b := m.num
  let w := parameterShiftVec I (1:K) u
  have aNZ : τ a≠0 := RatFunc.algebraMap_ne_zero m.denom_ne_zero
  have translate : w=τ ∘ rp := by
    funext j
    rw [show w j=parameterShift (1:K) (u j) from parameterShiftVec_apply _ _ _]
    change parameterShift (1:K) (algebraMap K[X] (RatFunc K) (r j))=
      algebraMap K[X] (RatFunc K) ((r j).comp (X+1))
    rw [parameterShift_polynomial,map_one]
  funext j
  apply (FaithfulSMul.algebraMap_injective K[X] (RatFunc K))
  change τ (a*(T.map C *ᵥ r) j)=τ (b*(Q.map C *ᵥ rp) j)
  rw [map_mul,map_mul,← polynomial_read_to_rational,← polynomial_read_to_rational,← translate]
  have e := congrFun transfer j
  change m*rationalRead Q w j=rationalRead T u j at e
  rw [← RatFunc.num_div_denom m] at e
  change τ b/τ a*rationalRead Q w j=rationalRead T u j at e
  rw [← e,← mul_assoc,← mul_div_assoc,mul_comm (τ a) (τ b),mul_div_cancel_right₀ _ aNZ]

/-- The physical zero-target predecessor and exact zero-image
conditions force a scalar numerator dividing X. The degree of the
numerator is paid by the actual primitive polynomial profile, so a
backward root run cannot wrap around in positive characteristic. -/
theorem rational_scalar_numerator_dvd_X_of_zero_image [IsAlgClosed K]
    (Q T D : Matrix κ I K) (P : Matrix I I K) (bDef : Q*P=D)
    (visible : Disjoint D.mulVecLin.ker Q.mulVecLin.ker)
    (Z : Submodule K (I → K))
    (target : Z.map P.mulVecLin=(D.mulVecLin.ker⊓T.mulVecLin.ker))
    (dead : D.mulVecLin.ker⊓T.mulVecLin.ker≤Z) (clock : Z≤T.mulVecLin.ker)
    (noPred : ∀ a : K, a≠0 → ∀ v z : I → K, z∈Z →
      T.mulVecLin v=a • D.mulVecLin v → T.mulVecLin v=Q.mulVecLin z → z=0)
    (r p : I → K[X]) (q : ℕ) (cap : ∀ i, (r i).natDegree≤q)
    (units : ∀ k : ℕ, 0<k → k≤q+2 → (k:K)≠0)
    (bezout : ∑ i, p i*r i=1)
    (m : RatFunc K) (mNZ : m≠0) :
    let τ := algebraMap K[X] (RatFunc K)
    let u := τ ∘ r
    u∈rationalPencilKernel T D 0 →
    m • rationalRead Q (parameterShiftVec I (1:K) u)=rationalRead T u →
    m.num∣(X : K[X]) := by
  classical
  intro τ u pencil transfer
  let a := m.denom
  let b := m.num
  let R (n : K) := fun i : I => (r i).eval n
  let rp (i : I) := (r i).comp (X+1)
  let H := D.mulVecLin.ker⊓T.mulVecLin.ker
  have aNZ : τ a≠0 := RatFunc.algebraMap_ne_zero m.denom_ne_zero
  have bNZ : b≠0 := RatFunc.num_ne_zero mNZ
  have coprime : IsCoprime b a := m.isCoprime_num_denom
  have Rlive (n : K) : R n≠0 := scalar_profile_eval_ne_zero r ⟨p,bezout⟩ n
  have ulive : u≠0 := by
    intro zero
    apply Rlive 0
    funext j
    have e : τ (r j)=0 := congrFun zero j
    change (r j).eval 0=0
    rw [(FaithfulSMul.algebraMap_injective K[X] (RatFunc K)) (e.trans (map_zero τ).symm),eval_zero]
  let w := parameterShiftVec I (1:K) u
  have wlive : w≠0 := by
    intro zero
    apply ulive
    funext j
    apply (parameterShift (1:K)).injective
    simpa only [w,parameterShiftVec_apply,map_zero,Pi.zero_apply] using congrFun zero j
  have wPen : w∈rationalPencilKernel T D 1 := by
    have e : (rationalPencilKernel T D 0).map (parameterShiftVec I (1:K)) =
        rationalPencilKernel T D 1 := by simpa only [add_zero] using map_rationalPencilKernel T D (1:K) 0
    exact e ▸ Submodule.mem_map_of_mem pencil
  have readLive : rationalRead T u≠0 := by
    intro zero
    have q0 : rationalRead Q w=0 := (smul_eq_zero_iff_right mNZ).mp (transfer.trans zero)
    exact wlive (Submodule.disjoint_def.mp (rationalPencil_disjoint_read Q T D 1 visible)
      w wPen (LinearMap.mem_ker.mpr q0))
  have primitivePoly : (T.map C *ᵥ r)=(X : K[X]) • (D.map C *ᵥ r) := by
    funext j
    have e := congrFun ((mem_rationalPencilKernel T D 0 u).mp pencil) j
    simp only [Pi.smul_apply,smul_eq_mul,map_zero,add_zero] at e
    change rationalRead T (τ ∘ r) j=RatFunc.X*rationalRead D (τ ∘ r) j at e
    rw [polynomial_read_to_rational,polynomial_read_to_rational,← RatFunc.algebraMap_X,← map_mul] at e
    exact (FaithfulSMul.algebraMap_injective K[X] (RatFunc K)) e
  have transferPoly : a • (T.map C *ᵥ r)=b • (Q.map C *ᵥ rp) :=
    rational_scalar_transfer_polynomial_clear Q T r m transfer
  have degB : b.natDegree≤q := by
    have existsLive : ∃ i, (T.map C *ᵥ r) i≠0 := by
      by_contra! no
      apply readLive
      funext j
      rw [Pi.zero_apply,show u=τ ∘ r from rfl,polynomial_read_to_rational,no j,map_zero]
    obtain ⟨j,nz⟩ := existsLive
    have divides : b∣(T.map C *ᵥ r) j :=
      coprime.dvd_of_dvd_mul_left ⟨(Q.map C *ᵥ rp) j,congrFun transferPoly j⟩
    apply (natDegree_le_of_dvd divides nz).trans
    change (∑ i, C (T j i)*r i).natDegree≤q
    exact natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans (cap i)
  have primEval (n : K) : T.mulVecLin (R n)=n • D.mulVecLin (R n) := by
    funext j
    have h := congrArg (fun p : K[X] => p.eval n) (congrFun primitivePoly j)
    simpa only [R,Matrix.mulVecLin_apply,Pi.smul_apply,smul_eq_mul,eval_mul,eval_X,eval_polynomial_read] using h
  have tranEval (n : K) : a.eval n • T.mulVecLin (R n)=b.eval n • Q.mulVecLin (R (n+1)) := by
    funext j
    have h := congrArg (fun p : K[X] => p.eval n) (congrFun transferPoly j)
    have sh : (fun i => (rp i).eval n)=R (n+1) := by
      funext i
      simp only [rp,R,eval_comp,eval_add,eval_X,eval_one]
    simpa only [R,Matrix.mulVecLin_apply,Pi.smul_apply,smul_eq_mul,eval_mul,eval_polynomial_read,sh] using h
  have cancelEval (b' : K[X]) (bEq : b=X*b') :
      a.eval 0 • D.mulVecLin (R 0)=b'.eval 0 • Q.mulVecLin (R 1) := by
    funext j
    have h := congrFun transferPoly j
    change a*(T.map C *ᵥ r) j=b*(Q.map C *ᵥ rp) j at h
    rw [show (T.map C *ᵥ r) j=X*(D.map C *ᵥ r) j from congrFun primitivePoly j,
      bEq,← mul_assoc,mul_comm a X,mul_assoc,mul_assoc] at h
    have hc := congrArg (fun p : K[X] => p.eval 0) (mul_left_cancel₀ X_ne_zero h)
    have sh : (fun i => (rp i).eval 0)=R 1 := by
      funext i
      simp only [rp,R,eval_comp,eval_add,eval_X,eval_one,zero_add]
    simpa only [R,Matrix.mulVecLin_apply,Pi.smul_apply,smul_eq_mul,eval_mul,eval_polynomial_read,sh] using hc
  have inH (n : K) (nz : n≠0) (root : b.eval n=0) : R n∈H := by
    have t0 := tranEval n
    rw [root,zero_smul] at t0
    have Tzero := (smul_eq_zero_iff_right (isCoprime_eval_other_ne_zero coprime n root)).mp t0
    exact ⟨LinearMap.mem_ker.mpr ((smul_eq_zero_iff_right nz).mp ((primEval n).symm.trans Tzero)),
      LinearMap.mem_ker.mpr Tzero⟩
  have previousRoot (n : K) (notOne : n≠1) (rz : R n∈Z) : b.eval (n-1)=0 := by
    by_contra betaNZ
    let k := n-1
    let y := a.eval k • R k
    let z := b.eval k • R n
    have hP : T.mulVecLin y=k • D.mulVecLin y := by
      change T.mulVecLin (a.eval k • R k)=k • D.mulVecLin (a.eval k • R k)
      rw [map_smul,map_smul,primEval,smul_comm (a.eval k)]
    have hC : T.mulVecLin y=Q.mulVecLin z := by
      change T.mulVecLin (a.eval k • R k)=Q.mulVecLin (b.eval k • R n)
      rw [map_smul,map_smul]
      have e := tranEval k
      rwa [show k+1=n from sub_add_cancel _ _] at e
    have z0 := noPred k (sub_ne_zero.mpr notOne) y z (Z.smul_mem _ rz) hP hC
    exact Rlive n ((smul_eq_zero_iff_right betaNZ).mp z0)
  have t0 : T.mulVecLin (R 0)=0 := by simpa only [zero_smul] using primEval 0
  have liftZero (z : I → K) (hz : z∈Z) (eq : D.mulVecLin (R 0)=D.mulVecLin z) : R 0∈Z := by
    have h : R 0-z∈H := by
      refine ⟨LinearMap.mem_ker.mpr (by rw [map_sub,eq,sub_self]),LinearMap.mem_ker.mpr ?_⟩
      rw [map_sub,t0,LinearMap.mem_ker.mp (clock hz),sub_self]
    simpa only [sub_add_cancel] using Z.add_mem (dead h) hz
  apply polynomial_dvd_X_of_paid_backward_roots b bNZ degB units
  · intro n nz notOne root
    exact previousRoot n notOne (dead (inH n nz root))
  · intro on
    have h1 := inH 1 one_ne_zero on
    have Q1 : Q.mulVecLin (R 1)≠0 := by
      intro e
      exact Rlive 1 (Submodule.disjoint_def.mp visible _ h1.1 (LinearMap.mem_ker.mpr e))
    have b0 : b.eval 0=0 := by
      have h := tranEval 0
      rw [t0,smul_zero,zero_add] at h
      exact (smul_eq_zero.mp h.symm).resolve_right Q1
    have a0 := isCoprime_eval_other_ne_zero coprime 0 b0
    obtain ⟨b',hb'⟩ := X_dvd_iff.mpr ((coeff_zero_eq_eval_zero b).trans b0)
    let h := (b'.eval 0/a.eval 0) • R 1
    have mem : h∈H := H.smul_mem _ h1
    have him : h∈Z.map P.mulVecLin := by rw [target]; exact mem
    obtain ⟨z,hz,hit⟩ := him
    have eq : D.mulVecLin (R 0)=D.mulVecLin z := by
      apply sub_eq_zero.mp
      apply (smul_eq_zero_iff_right a0).mp
      have dz : D.mulVecLin z=(b'.eval 0/a.eval 0) • Q.mulVecLin (R 1) := by
        rw [← bDef,Matrix.mulVecLin_mul,LinearMap.comp_apply,hit,map_smul]
      rw [smul_sub,cancelEval b' hb',dz,smul_smul,mul_comm (a.eval 0),
        div_mul_cancel₀ _ a0,sub_self]
    have prev := previousRoot 0 zero_ne_one (liftZero z hz eq)
    simpa only [zero_sub] using prev
  · rintro ⟨b',hb'⟩
    have b0 : b.eval 0=0 := by rw [hb',eval_mul,eval_pow,eval_X,zero_pow (by decide),zero_mul]
    have a0 := isCoprime_eval_other_ne_zero coprime 0 b0
    have h := cancelEval (X*b') (by rw [hb',pow_two,mul_assoc])
    rw [eval_mul,eval_X,zero_mul,zero_smul] at h
    have d0 : D.mulVecLin (R 0)=0 := (smul_eq_zero_iff_right a0).mp h
    have prev := previousRoot 0 zero_ne_one (dead ⟨LinearMap.mem_ker.mpr d0,LinearMap.mem_ker.mpr t0⟩)
    simpa only [zero_sub] using prev

end RKResearch.Certified.Graded.Chronological
