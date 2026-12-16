module

public import RKCert.ReviewedNative.Chronological.RationalScalarNumerator
public import RKCert.ReviewedNative.Chronological.PolynomialClockParameter
import RKCert.ReviewedNative.Chronological.RationalTerminalErrors
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

public section

/-! # Normalize the actual scalar rate after its numerator is known -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Polynomial

set_option maxHeartbeats 2500000

/-- A paid primitive profile with a proper maximum two degrees above
its detecting head has the exact multiplier dictated by that degree,
once its reduced numerator divides X. A polynomial kernel cap
compares the two leading terms on the same coordinate. -/
theorem rational_scalar_clock_denominator_of_numerator_X
    {K I J κ : Type*} [Field K] [Fintype I] [DecidableEq I]
    (Q T D : Matrix κ I K) (x : I → K) (clock : Q*diagonal x=T) (head : J → I)
    (see : ∀ v∈Q.mulVecLin.ker, (∀ i, v (head i)=0) → v=0)
    (r : I → K[X]) (j : I) (proper : x j≠0)
    (large : 2≤(r j).natDegree) (unitDegree : ((r j).natDegree:K)≠0)
    (gap : ∀ i, (r (head i)).natDegree+2≤(r j).natDegree)
    (m : RatFunc K) (mNZ : m≠0) (numerator : m.num∣(X : K[X])) :
    let τ := algebraMap K[X] (RatFunc K)
    let u := τ ∘ r
    u∈rationalPencilKernel T D 0 →
    m • rationalRead Q (parameterShiftVec I (1:K) u)=rationalRead T u →
    m.denom=X+C ((r j).natDegree:K) ∧ m.num=C (x j)*X ∧
      τ (X+C ((r j).natDegree:K)) • rationalRead D u =
        RatFunc.C (x j) • rationalRead Q (parameterShiftVec I (1:K) u) := by
  classical
  intro τ u pencil transfer
  let a := m.denom
  let b := m.num
  let q := (r j).natDegree
  let w := parameterShiftVec I (1:K) u
  let rp (i : I) := (r i).comp (X+1)
  let E (i : I) := a*C (x i)*r i-b*taylor 1 (r i)
  have clear : a • (T.map C *ᵥ r)=b • (Q.map C *ᵥ rp) :=
    rational_scalar_transfer_polynomial_clear Q T r m transfer
  have mapDiag : (diagonal x).map C=diagonal (fun i => C (x i)) := by
    ext i j
    simp only [Matrix.map_apply,Matrix.diagonal_apply]
    split <;> simp
  have form : E=a • ((diagonal x).map C).mulVecLin r-b • rp := by
    funext i
    rw [Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,mapDiag,Matrix.mulVecLin_apply,Matrix.mulVec_diagonal]
    change a*C (x i)*r i-b*taylor 1 (r i)=a*(C (x i)*r i)-b*rp i
    rw [mul_assoc a,show taylor 1 (r i)=rp i by rw [taylor_apply,map_one]]
  have zero : (Q.map C).mulVecLin E=0 := by
    rw [form,map_sub,map_smul,map_smul,← LinearMap.comp_apply,← Matrix.mulVecLin_mul,
      ← Matrix.map_mul,clock]
    exact sub_eq_zero.mpr clear
  let n := max a.natDegree b.natDegree
  have capHead : ∀ i, (E (head i)).natDegree≤n+q-2 := by
    intro i
    have l := (natDegree_mul_le (p := a*C (x (head i))) (q := r (head i))).trans
      (Nat.add_le_add_right (natDegree_mul_le (p := a) (q := C (x (head i)))) _)
    rw [natDegree_C,add_zero] at l
    have rr := natDegree_mul_le (p := b) (q := taylor 1 (r (head i)))
    rw [natDegree_taylor] at rr
    have hx := gap i
    have left : (a*C (x (head i))*r (head i)).natDegree≤n+q-2 := by
      have c : a.natDegree≤n := le_max_left _ _
      change (r (head i)).natDegree+2≤q at hx
      omega
    have right : (b*taylor 1 (r (head i))).natDegree≤n+q-2 := by
      have c : b.natDegree≤n := le_max_right _ _
      change (r (head i)).natDegree+2≤q at hx
      omega
    exact (natDegree_sub_le _ _).trans (max_le left right)
  have all := polynomial_read_kernel_degree_cap Q head see E zero (n+q-2) capHead j
  have eBound : (E j).natDegree+2≤max a.natDegree b.natDegree+(r j).natDegree := by
    change (E j).natDegree≤n+q-2 at all
    change 2≤q at large
    change _≤n+q
    omega
  obtain ⟨aEq,bEq⟩ := polynomial_clock_parameter_of_numerator_dvd_X (r j) a b (x j) proper
    m.monic_denom (RatFunc.num_ne_zero mNZ) numerator large unitDegree eBound
  refine ⟨aEq,bEq,?_⟩
  funext i
  have bridge : w=τ ∘ rp := by
    funext i
    rw [show w i=parameterShift (1:K) (u i) from parameterShiftVec_apply _ _ _]
    change parameterShift (1:K) (algebraMap K[X] (RatFunc K) (r i))=
      algebraMap K[X] (RatFunc K) ((r i).comp (X+1))
    rw [parameterShift_polynomial,map_one]
  have h := congrArg τ (congrFun clear i)
  change τ (a*(T.map C *ᵥ r) i)=τ (b*(Q.map C *ᵥ rp) i) at h
  rw [map_mul,map_mul,← polynomial_read_to_rational,← polynomial_read_to_rational,← bridge,
    aEq,bEq,map_mul,RatFunc.algebraMap_C,RatFunc.algebraMap_X] at h
  have prim := congrFun ((mem_rationalPencilKernel T D 0 u).mp pencil) i
  simp only [Pi.smul_apply,smul_eq_mul,map_zero,add_zero] at prim
  change rationalRead T (τ ∘ r) i=RatFunc.X*rationalRead D u i at prim
  rw [prim] at h
  change τ (X+C (q:K))*rationalRead D u i=RatFunc.C (x j)*rationalRead Q w i
  apply mul_left_cancel₀ (RatFunc.X_ne_zero (K := K))
  calc
    _ = τ (X+C (q:K))*(RatFunc.X*rationalRead D u i) := by ring
    _ = (RatFunc.C (x j)*RatFunc.X)*rationalRead Q w i := h
    _ = _ := by ring

/-- A cleared affine scalar profile that attains a proper maximum
two degrees above the detecting head has the exact affine
parameter given by its natural degree. This comparison needs no
division by the degree cast and uses the same primitive profile. -/
theorem rational_scalar_clock_of_cleared_affine_profile
    {K I J κ : Type*} [Field K] [Fintype I] [DecidableEq I]
    (Q Tm R : Matrix κ I K) (x : I → K) (Q₀ : Q*diagonal x=Tm) (head : J → I)
    (sees : ∀ v∈Q.mulVecLin.ker, (∀ i, v (head i)=0) → v=0)
    (r : I → K[X]) (j : I) (positive : 2≤(r j).natDegree)
    (gap : ∀ k, (r (head k)).natDegree+2≤(r j).natDegree)
    (μ ε : K) (μ₀ : μ≠0) :
    let ρ := algebraMap K[X] (RatFunc K)
    let u := ρ ∘ r
    u∈rationalPencilKernel Tm R 0 →
    ρ (X+C ε) • rationalRead R u=
      RatFunc.C μ • rationalRead Q (parameterShiftVec I (1:K) u) →
    x j=μ ∧ ε=((r j).natDegree:K) := by
  classical
  intro ρ u penr scalar
  let q := (r j).natDegree
  let Xr : RatFunc K := RatFunc.X
  let error (k : I) : K[X] := C (x k)*(X*r k)+C (x k*ε)*r k-C μ*(X*taylor 1 (r k))
  let err := ρ ∘ error
  let a := (algebraMap K[X] (RatFunc K)) (X+C ε)
  let B := diagonal x
  have errE : err=a • rationalRead B u-(Xr*RatFunc.C μ) • parameterShiftVec I (1:K) u := by
    funext k
    have td : rationalRead B u k=x k • u k := rationalRead_diagonal_apply x u k
    simp only [Pi.sub_apply,Pi.smul_apply,parameterShiftVec_apply,smul_eq_mul]
    rw [td,RatFunc.smul_eq_C_mul]
    have s' : parameterShift (1:K) (u k)=ρ (taylor 1 (r k)) := parameterShift_polynomial 1 (r k)
    rw [s']
    change (algebraMap K[X] (RatFunc K)) (error k)=_
    have Ximage : (algebraMap K[X] (RatFunc K)) X=Xr := rfl
    change ρ (error k)=ρ (X+C ε)*(RatFunc.C (x k)*ρ (r k))-(Xr*RatFunc.C μ)*ρ (taylor 1 (r k))
    have Cimage (k : K) : ρ (C k)=RatFunc.C k := RatFunc.algebraMap_C _
    change ρ X=Xr at Ximage
    simp only [error,map_sub,map_add,map_mul,Cimage,Ximage]
    ring
  have prr : rationalRead Tm u=Xr • rationalRead R u := by
    simpa only [map_zero,add_zero] using (mem_rationalPencilKernel Tm R 0 u).mp penr
  have eqErr : rationalRead Q err=0 := by
    rw [errE,map_sub,map_smul,map_smul,← LinearMap.comp_apply,← rationalRead_mul,Q₀,prr,
      smul_comm a Xr]
    rw [scalar,
      smul_smul,sub_self]
  have errDeg (k : I) : (error k).natDegree≤(r k).natDegree+1 := by
    dsimp only [error]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine (natDegree_C_mul_le _ _).trans ((natDegree_mul_le (p := X) (q := r k)).trans ?_)
        rw [natDegree_X,Nat.add_comm]
      · exact (natDegree_C_mul_le _ _).trans (Nat.le_succ _)
    · refine (natDegree_C_mul_le _ _).trans ((natDegree_mul_le (p := X) (q := taylor 1 (r k))).trans ?_)
      rw [natDegree_X,natDegree_taylor,Nat.add_comm]
  have polyNull : (Q.map C).mulVecLin error=0 := by
    funext j
    apply FaithfulSMul.algebraMap_injective K[X] (RatFunc K)
    change ρ ((Q.map C *ᵥ error) j)=ρ 0
    rw [← polynomial_read_to_rational,show ρ ∘ error=err from rfl,eqErr,map_zero,Pi.zero_apply]
  have capCharge (k : J) : (error (head k)).natDegree≤q-1 := by
    have e := errDeg (head k)
    have b := gap k
    omega
  have atM := polynomial_read_kernel_degree_cap Q head sees error polyNull (q-1) capCharge j
  have below : (error j).natDegree<q := by omega
  exact polynomial_clock_shift_of_two_lost_coeffs (r j) (by omega : 0<q) (x j) μ ε μ₀ below

end RKResearch.Certified.Graded.Chronological
