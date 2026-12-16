module

public import RKCert.ReviewedNative.Chronological.RationalPencilDegree
public import RKCert.ReviewedNative.Chronological.ScalarEndpointProfile
public import RKCert.ReviewedNative.Chronological.RationalTerminalErrors
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

public section

/-! # Give a rational line a primitive polynomial column -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Polynomial

/-- A nonzero finite rational column is a nonzero scalar times a
primitive polynomial column. The coefficients of a Bézout read are
provided at the same time, even when no affine pair is known. -/
theorem rational_column_primitive_polynomial_profile
    {K I : Type*} [Field K] [Fintype I] (v : I → RatFunc K) (v₀ : v≠0) :
    let τ := algebraMap K[X] (RatFunc K)
    ∃ (p a : I → K[X]) (s : RatFunc K),
      s≠0 ∧ (∑ i, a i*p i)=1 ∧ ∀ i, v i=τ (p i)*s := by
  classical
  intro τ
  let d := ∏ i, (v i).denom
  let p₀ (i : I) := (∏ j ∈ Finset.univ.erase i, (v j).denom)*(v i).num
  have d₀ : d≠0 := Finset.prod_ne_zero_iff.mpr fun i _ => (v i).denom_ne_zero
  have cleared (i : I) : τ (p₀ i)=τ d*v i := by
    have step : τ (v i).denom*v i=τ (v i).num :=
      (mul_comm _ _).trans ((eq_div_iff (RatFunc.algebraMap_ne_zero (v i).denom_ne_zero)).mp
        (RatFunc.num_div_denom (v i)).symm)
    have split : (∏ j ∈ Finset.univ.erase i, (v j).denom)*(v i).denom=d :=
      Finset.prod_erase_mul Finset.univ (fun i => (v i).denom) (Finset.mem_univ i)
    rw [← split]
    simp only [p₀,map_mul,mul_assoc,step]
  let S := Ideal.span (Set.range p₀)
  let g := Submodule.IsPrincipal.generator S
  have gp (i) : p₀ i∈S := Ideal.subset_span ⟨i,rfl⟩
  obtain ⟨a,ap⟩ := Ideal.mem_span_range_iff_exists_fun.mp
    (Submodule.IsPrincipal.generator_mem S)
  have factor (i) : ∃ p : K[X], p₀ i=p*g := by
    exact (Submodule.IsPrincipal.mem_iff_eq_smul_generator S).mp (gp i)
  choose p hp using factor
  have g₀ : g≠0 := by
    intro zero
    apply v₀
    funext i
    have e := (cleared i).symm
    rw [hp,zero,mul_zero,map_zero] at e
    exact (mul_eq_zero.mp e).resolve_left (RatFunc.algebraMap_ne_zero d₀)
  have bz : (∑ i, a i*p i)=1 := by
    apply mul_right_cancel₀ g₀
    rw [Finset.sum_mul,one_mul]
    convert ap using 1
    exact Finset.sum_congr rfl (fun i _ => by rw [hp i,mul_assoc])
  refine ⟨p,a,τ g/τ d,div_ne_zero (RatFunc.algebraMap_ne_zero g₀) (RatFunc.algebraMap_ne_zero d₀),bz,?_⟩
  intro i
  rw [← mul_div_assoc,← map_mul,← hp i,cleared,mul_comm]
  exact (mul_div_cancel_right₀ (v i) (RatFunc.algebraMap_ne_zero d₀)).symm

/-- A one-column rational transfer has a primitive polynomial basis
with a nonzero scalar multiplier. The multiplier is the exact scalar
gauge of the given matrix, not merely a new independent solution. -/
theorem rational_scalar_transfer_of_polynomial_profile
    {K I κ : Type*} [Field K] [Fintype I]
    (Q T D : Matrix κ I K) (U : Matrix I (Fin 1) (RatFunc K)) (G : Matrix (Fin 1) (Fin 1) (RatFunc K))
    (inj : Function.Injective U.mulVecLin) (unit : IsUnit G)
    (pencil : (fun i => U i 0)∈rationalPencilKernel T D 0)
    (transfer : Q.map (algebraMap K (RatFunc K)) * U.map (parameterShift (1:K)) * G =
      T.map (algebraMap K (RatFunc K)) * U) :
    let τ := algebraMap K[X] (RatFunc K)
    ∃ (p a : I → K[X]) (s : RatFunc K),
      s≠0 ∧ (∑ i, a i*p i)=1 ∧ (∀ i, U i 0=τ (p i)*s) ∧
      let m := G 0 0 * parameterShift (1:K) s / s
      let u := τ ∘ p
      m≠0 ∧ u∈rationalPencilKernel T D 0 ∧
      m • rationalRead Q (parameterShiftVec I (1:K) u) = rationalRead T u := by
  classical
  intro τ
  let z := fun i => U i 0
  have zNZ : z≠0 := by
    intro zero
    have zeroU : U=0 := by
      ext i j
      rw [show j=0 from Subsingleton.elim _ _]
      exact congrFun zero i
    have no : (fun _ : Fin 1 => (1 : RatFunc K))=0 := inj (by rw [zeroU,Matrix.mulVecLin_zero]; rfl)
    exact one_ne_zero (congrFun no 0)
  obtain ⟨p,a,s,sNZ,bezout,pEq⟩ := rational_column_primitive_polynomial_profile z zNZ
  let u := τ ∘ p
  have zEq : z=s • u := funext fun i => (pEq i).trans (mul_comm _ _)
  have uPen : u∈rationalPencilKernel T D 0 := by
    have scaled := Submodule.smul_mem (rationalPencilKernel T D 0) s⁻¹ pencil
    change s⁻¹ • z∈rationalPencilKernel T D 0 at scaled
    rwa [zEq,smul_smul,inv_mul_cancel₀ sNZ,one_smul] at scaled
  have gNZ : G 0 0≠0 := by
    intro zero
    apply IsUnit.ne_zero unit
    ext i j
    rw [show i=0 from Subsingleton.elim _ _,show j=0 from Subsingleton.elim _ _]
    exact zero
  have shNZ : parameterShift (1:K) s≠0 :=
    fun eq => sNZ ((parameterShift (1:K)).injective (eq.trans (map_zero _).symm))
  have sh : parameterShiftVec I (1:K) z=parameterShift (1:K) s • parameterShiftVec I (1:K) u := by
    funext i
    rw [parameterShiftVec_apply,Pi.smul_apply,parameterShiftVec_apply,zEq,Pi.smul_apply,smul_eq_mul,map_mul]
    rfl
  have transZ : G 0 0 • rationalRead Q (parameterShiftVec I (1:K) z)=rationalRead T z := by
    funext i
    have eq := congrArg (fun R : Matrix κ (Fin 1) (RatFunc K) => R i 0) transfer
    simp only [Matrix.mul_apply,Fin.sum_univ_one,Matrix.map_apply] at eq
    rw [Pi.smul_apply,smul_eq_mul,rationalRead_apply_sum,rationalRead_apply_sum]
    simp only [Algebra.smul_def,parameterShiftVec_apply]
    exact (mul_comm _ _).trans eq
  let m := G 0 0*parameterShift (1:K) s/s
  refine ⟨p,a,s,sNZ,bezout,pEq,div_ne_zero (mul_ne_zero gNZ shNZ) sNZ,uPen,?_⟩
  rw [sh,zEq,LinearMap.map_smul,LinearMap.map_smul] at transZ
  funext i
  have e := congrFun transZ i
  let q := rationalRead Q (parameterShiftVec I (1:K) u) i
  let t := rationalRead T u i
  change G 0 0*(parameterShift (1:K) s*q)=s*t at e
  change m*q=t
  apply mul_right_cancel₀ sNZ
  calc
    m*q*s=G 0 0*(parameterShift (1:K) s*q) := by
      rw [mul_right_comm m q s,show m*s=(G 0 0*parameterShift (1:K) s) from div_mul_cancel₀ _ sNZ,mul_assoc]
    _ = t*s := e.trans (mul_comm _ _)

/-- If an exact whole-chain basis has one column and its final rows
are the translated moving column, a primitive polynomial profile
of that same column supplies a pivot-normalized generator of the
whole kernel, with the final polynomial Bézout read preserved. -/
theorem rational_scalar_chain_final_polynomial_profile
    {K I ξ : Type*} [Field K] [Fintype I]
    (U : Matrix I (Fin 1) (RatFunc K)) (V : Matrix ξ (Fin 1) (RatFunc K))
    (a : K) (f : I → ξ) (profile : V.submatrix f id=U.map (parameterShift a))
    (p c : I → K[X]) (s : RatFunc K) (sNZ : s≠0)
    (state : ∀ i, U i 0=algebraMap K[X] (RatFunc K) (p i)*s)
    (bezout : ∑ i, c i*p i=1) :
    let τ := algebraMap K[X] (RatFunc K)
    let E := LinearMap.range V.mulVecLin
    let pa (i : I) := (p i).comp (X+C a)
    let ca (i : I) := (c i).comp (X+C a)
    ∃ (j : I) (v : ξ → RatFunc K), p j≠0 ∧ (∀ i, (p i).natDegree≤(p j).natDegree) ∧
      pa j≠0 ∧ v∈E ∧ (∀ w∈E, ∃ k : RatFunc K, w=k • v) ∧
      (∀ i, v (f i)=τ (pa i)/τ (pa j)) ∧ (∑ i, ca i*pa i)=1 := by
  classical
  intro τ E pa ca
  let σ := parameterShift a
  have sShift : σ s≠0 := fun eq => sNZ (σ.injective (eq.trans (map_zero _).symm))
  have literal (i : I) : V (f i) 0=τ (pa i)*σ s := by
    have e := congrArg (fun M : Matrix I (Fin 1) (RatFunc K) => M i 0) profile
    change V (f i) 0=σ (U i 0) at e
    rw [e,state,map_mul,parameterShift_polynomial]
  have act (r : Fin 1 → RatFunc K) (i : I) : V.mulVecLin r (f i)=(τ (pa i)*σ s)*r 0 := by
    change (∑ j, V (f i) j*r j)=_
    rw [Fin.sum_univ_one,literal]
  have live : ∃ i, p i≠0 := by
    by_contra! no
    simp only [no,mul_zero,Finset.sum_const_zero] at bezout
    exact zero_ne_one bezout
  let S := Finset.univ.filter (fun i => p i≠0)
  obtain ⟨i,hi⟩ := live
  obtain ⟨j,hj,maximal⟩ := Finset.exists_max_image S (fun j => (p j).natDegree)
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  have pj : p j≠0 := (Finset.mem_filter.mp hj).2
  have paNZ : τ (pa j)≠0 := by
    rw [← parameterShift_polynomial]
    exact fun zero => (RatFunc.algebraMap_ne_zero pj)
      (σ.injective (zero.trans (map_zero _).symm))
  have pa₀ : pa j≠0 := fun eq => paNZ (by rw [eq,map_zero])
  have vis : Set.InjOn (fun (w : ξ → RatFunc K) i => w (f i)) E := by
    rintro _ ⟨b,rfl⟩ _ ⟨d,rfl⟩ eq
    apply congrArg V.mulVecLin
    funext i
    rw [show i=0 from Subsingleton.elim _ _]
    apply mul_left_cancel₀ (mul_ne_zero paNZ sShift)
    simpa only [act] using congrFun eq j
  have fig (w : ξ → RatFunc K) (hw : w∈E) : ∃ s' : RatFunc K,
      ∀ i, w (f i)=s' * τ (pa i) := by
    obtain ⟨b,rfl⟩ := hw
    exact ⟨σ s*b 0,fun i => by rw [act,mul_assoc,mul_comm]⟩
  have oneVec : ∃ w∈E, w (f j)≠0 :=
    ⟨V.mulVecLin (fun _ => 1),LinearMap.mem_range_self _ _,
      by rw [act,mul_one]; exact mul_ne_zero paNZ sShift⟩
  obtain ⟨v,hv,line,eq⟩ := normalized_kernel_line_of_final_profile E f pa j pa₀ vis fig oneVec
  refine ⟨j,v,pj,?_,pa₀,hv,line,eq,?_⟩
  · intro i
    by_cases z : p i=0
    · rw [z,natDegree_zero]
      exact Nat.zero_le _
    · exact maximal i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,z⟩)
  · have e := congrArg (Polynomial.taylorEquiv a) bezout
    simp only [map_sum,map_mul,map_one] at e
    exact e


/-- A regular literal pivot compares normalized rational growth
with the natural degrees of the same polynomial profile. A positive
attained growth cap measures the exact degree gap above that pivot
and gives the same gap at every regular coordinate. -/
theorem rational_polynomial_profile_degree_gap
    {K I : Type*} [Field K] (p : I → K[X]) (u : I → RatFunc K) (s : RatFunc K) (s₀ : s≠0)
    (profile : ∀ i, u i=s*algebraMap K[X] (RatFunc K) (p i))
    (b j : I) (e : ℕ) (e₀ : 0<e) (pivot : u b=1)
    (peak : (u j).intDegree=(e:ℤ)) (cap : ∀ i, (u i).intDegree≤(e:ℤ)) :
    (p j).natDegree=(p b).natDegree+e ∧ e≤(p j).natDegree ∧
      (∀ i, (p i).natDegree≤(p j).natDegree) ∧
      ∀ i, (u i).intDegree≤0 → (p i).natDegree+e≤(p j).natDegree := by
  have bNZ : p b≠0 := by
    intro zero
    rw [profile,zero,map_zero,mul_zero] at pivot
    exact zero_ne_one pivot
  have jNZ : p j≠0 := by
    intro zero
    rw [profile,zero,map_zero,mul_zero,RatFunc.intDegree_zero] at peak
    omega
  have scaleDegree {i : I} (iNZ : p i≠0) : (u i).intDegree=s.intDegree+(p i).natDegree := by
    rw [profile,RatFunc.intDegree_mul s₀ (RatFunc.algebraMap_ne_zero iNZ)]
    exact congrArg (fun d : ℤ => s.intDegree+d) (RatFunc.intDegree_polynomial (p := p i))
  have sDeg : s.intDegree= -((p b).natDegree:ℤ) := by
    have d := scaleDegree bNZ
    rw [pivot,RatFunc.intDegree_one] at d
    omega
  have d := scaleDegree jNZ
  rw [peak,sDeg] at d
  have jDeg : (p j).natDegree=(p b).natDegree+e := by omega
  have ej : e≤(p j).natDegree := by omega
  refine ⟨jDeg,ej,?_,?_⟩
  · intro i
    by_cases zero : p i=0
    · rw [zero,natDegree_zero]
      exact Nat.zero_le _
    · have deg := cap i
      rw [scaleDegree zero,sDeg] at deg
      omega
  · intro i bound
    by_cases zero : p i=0
    · simpa only [zero,natDegree_zero,zero_add] using ej
    · rw [scaleDegree zero,sDeg] at bound
      omega

/-- A single primitive polynomial outer profile of a rational
matrix transfer gives the exact cleared affine scalar law. The
cancellation uses the same nonzero row factor and the same
pencil, not a separate normalized scalar state. -/
theorem rational_polynomial_outer_affine_profile
    {K I κ β : Type*} [Field K] [Fintype I] [Fintype κ] [Fintype β]
    (Kq Kt Kd : Matrix κ I K) (U : Matrix I β (RatFunc K))
    (M : Matrix β β (RatFunc K)) (r : I → K[X]) (f : β → RatFunc K) (μ ε : K)
    (fnz : f≠0) :
    let ρ := algebraMap K[X] (RatFunc K)
    let τ := algebraMap K (RatFunc K)
    let u := ρ ∘ r
    U=vecMulVec u f →
    (∀ j, (fun k => U k j)∈rationalPencilKernel Kt Kd 0) →
    Kq.map τ*(U.map (parameterShift (1:K)))*M=Kt.map τ*U →
    ρ (X+C ε) • rationalRowShift M f=(RatFunc.X*RatFunc.C μ) • f →
    u∈rationalPencilKernel Kt Kd 0 ∧
    ρ (X+C ε) • rationalRead Kd u=RatFunc.C μ • rationalRead Kq (parameterShiftVec I (1:K) u) := by
  classical
  intro ρ τ u out pen tr scalar
  let S := rationalRowShift M
  let σ (a : K) := parameterShift a
  obtain ⟨j,j₀⟩ : ∃ j, f j≠0 := by
    by_contra! no
    exact fnz (funext no)
  have col (j : β) : (fun k => U k j)=f j • u := by
    funext k
    have h := congrArg (fun A : Matrix I (β) (RatFunc K) => A k j) out
    exact h.trans (mul_comm _ _)
  have pu : u∈rationalPencilKernel Kt Kd 0 := by
    have mem := pen j
    rw [col] at mem
    have inv := (rationalPencilKernel Kt Kd 0).smul_mem (f j)⁻¹ mem
    rwa [smul_smul,inv_mul_cancel₀ j₀,one_smul] at inv
  have shiftedOut (a : K) : U.map (σ a)=vecMulVec (σ a ∘ u) (σ a ∘ f) := by
    rw [out]
    ext k j
    exact map_mul (σ a) (u k) (f j)
  have mv : Kq.map τ*(U.map (σ (1:K)))*M=Kt.map τ*U := tr
  rw [shiftedOut,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul] at mv
  conv_rhs at mv => rw [out,Matrix.mul_vecMulVec]
  have eq (k : κ) :
      rationalRead Kq (parameterShiftVec I (1:K) u) k*S f j=rationalRead Kt u k*f j := by
    have hu : parameterShiftVec I (1:K) u=σ (1:K) ∘ u :=
      funext fun k => parameterShiftVec_apply (1:K) u k
    change rationalRead Kq (parameterShiftVec I (1:K) u) k*rationalRowShift M f j=_
    rw [hu,rationalRowShift_apply]
    exact congrArg (fun A : Matrix κ (β) (RatFunc K) => A k j) mv
  have pd : rationalRead Kt u=(RatFunc.X : RatFunc K) • rationalRead Kd u := by
    simpa only [map_zero,add_zero] using (mem_rationalPencilKernel Kt Kd 0 u).mp pu
  have sc : ρ (X+C ε)*S f j=((RatFunc.X : RatFunc K)*RatFunc.C μ)*f j := congrFun scalar j
  have read : ρ (X+C ε) • rationalRead Kd u=
      RatFunc.C μ • rationalRead Kq (parameterShiftVec I (1:K) u) := by
    funext k
    let q := rationalRead Kq (parameterShiftVec I (1:K) u) k
    let t := rationalRead Kt u k
    let b := rationalRead Kd u k
    let Xr : RatFunc K := RatFunc.X
    let l := ρ (X+C ε)
    let a := RatFunc.C μ
    change l*b=a*q
    have eqd : t=Xr*b := congrFun pd k
    have e := eq k
    change q*S f j=t*f j at e
    have s : l*S f j=Xr*a*f j := sc
    apply mul_left_cancel₀ (mul_ne_zero (show Xr≠0 from RatFunc.X_ne_zero) j₀)
    calc
      _ = l*(t*f j) := by rw [eqd]; ring
      _ = q*(l*S f j) := by rw [← e]; ring
      _ = _ := by rw [s]; ring
  exact ⟨pu,read⟩

end RKResearch.Certified.Graded.Chronological
