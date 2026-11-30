module
public import SDIRKSevenBorderIngress
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

@[expose] public section

namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch Module Reverse
open scoped Matrix BigOperators

noncomputable section

variable {K : Type*} [Field K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8 → K} {z : K}

/-- The first three actual rows, in their chronological order. -/
def frontStage (i : Fin 3) : Fin 8 := i.castLE (by decide)

/-- The last three actual rows, in reverse chronological order. -/
def rearStage (i : Fin 3) : Fin 8 := (frontStage i).rev

def bankClock (z : K) (A : Matrix (Fin 8) (Fin 8) K) (p : Fin 3 → Fin 8) : Fin 3 → K :=
  fun i => clock z A (p i)

/-- Only literal within-bank clock distinctness and six nonzero seeds are
required. No premise prevents a collision between the two banks. -/
structure LiteralBanks (z : K) (A : Matrix (Fin 8) (Fin 8) K) : Prop where
  frontDistinct : Function.Injective (bankClock z A frontStage)
  rearDistinct : Function.Injective (bankClock z A rearStage)
  frontNonzero : ∀ i, seed z A (frontStage i) ≠ 0
  rearNonzero : ∀ i, seed z A (rearStage i) ≠ 0

/-- Evaluation of the quadratic coefficients in the basis `1,X,X²`. -/
def quadraticEval (x : Fin 3 → K) : (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
  Matrix.mulVecLin (Matrix.vandermonde x)

lemma quadraticEval_apply (x q : Fin 3 → K) (i : Fin 3) :
    quadraticEval x q i = ∑ j : Fin 3, (x i)^j.val * q j := rfl

/-- The actual Vandermonde inverse in each literal bank. -/
def interpolate (x : Fin 3 → K) (hx : Function.Injective x) : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K) := by
  have hi : Function.Injective (quadraticEval x) := by
    intro p q h
    have hz : quadraticEval x (p-q) = 0 := by rw [map_sub, h, sub_self]
    apply sub_eq_zero.mp
    apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero hx
    intro i
    simpa only [quadraticEval_apply, Pi.zero_apply] using congrFun hz i
  exact (LinearEquiv.ofBijective (quadraticEval x) ⟨hi, LinearMap.surjective_of_injective hi⟩).symm

@[simp] theorem interpolate_eval (x : Fin 3 → K) (hx : Function.Injective x) (q : Fin 3 → K) :
    interpolate x hx (quadraticEval x q) = q := by
  unfold interpolate
  exact LinearEquiv.symm_apply_apply _ _

@[simp] theorem eval_interpolate (x : Fin 3 → K) (hx : Function.Injective x) (q : Fin 3 → K) :
    quadraticEval x (interpolate x hx q) = q := by
  apply (interpolate x hx).injective
  rw [interpolate_eval]

/-- Actual sampled values divided pointwise by the actual seed. -/
def dividedRead (z : K) (A : Matrix (Fin 8) (Fin 8) K) (p : Fin 3 → Fin 8) :
    (Fin 8 → K) →ₗ[K] (Fin 3 → K) :=
  LinearMap.pi (fun i => (seed z A (p i))⁻¹ • LinearMap.proj (p i))

lemma dividedRead_apply (p : Fin 3 → Fin 8) (f : Fin 8 → K) (i : Fin 3) :
    dividedRead z A p f i = (seed z A (p i))⁻¹ * f (p i) := rfl

/-- Restrict, divide by the known stage seed, and interpolate in a common
physical polynomial variable. No whole-table rank hypothesis is used. -/
def trace (z : K) (A : Matrix (Fin 8) (Fin 8) K) (p : Fin 3 → Fin 8)
    (hx : Function.Injective (bankClock z A p)) : (Fin 8 → K) →ₗ[K] (Fin 3 → K) :=
  (interpolate (bankClock z A p) hx).toLinearMap.comp (dividedRead z A p)

@[simp] theorem evaluate_trace (p : Fin 3 → Fin 8)
    (h : Function.Injective (bankClock z A p)) (f : Fin 8 → K) :
    quadraticEval (bankClock z A p) (trace z A p h f) = dividedRead z A p f := by
  exact eval_interpolate _ h _

/-- Same normalized seed on both banks after undoing their recorded scale. -/
theorem evaluate_trace_square (p : Fin 3 → Fin 8)
    (h : Function.Injective (bankClock z A p)) (hg : ∀ i, seed z A (p i) ≠ 0) :
    quadraticEval (bankClock z A p) (trace z A p h (seedSquare z A)) =
      fun i => seed z A (p i) := by
  rw [evaluate_trace]
  funext i
  rw [dividedRead_apply]
  change (seed z A (p i))⁻¹ * (seed z A (p i) * seed z A (p i)) = seed z A (p i)
  rw [← mul_assoc, inv_mul_cancel₀ (hg i), one_mul]

/-- The three genuine seed columns multiplied by constants, clock, and
clock-square. -/
def clockSignal (z : K) (A : Matrix (Fin 8) (Fin 8) K) :
    (Fin 3 → K) →ₗ[K] (Fin 8 → K) :=
  ∑ j : Fin 3, (LinearMap.proj j).smulRight (clockSeed z A j.val)

lemma clockSignal_apply (q : Fin 3 → K) :
    clockSignal z A q = ∑ j : Fin 3, q j • clockSeed z A j.val := by
  simp only [clockSignal, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]

lemma trace_signal (p : Fin 3 → Fin 8) (h : Function.Injective (bankClock z A p))
    (hg : ∀ i, seed z A (p i) ≠ 0) (q : Fin 3 → K) :
    trace z A p h (clockSignal z A q) = q := by
  have he : dividedRead z A p (clockSignal z A q) = quadraticEval (bankClock z A p) q := by
    funext i
    rw [dividedRead_apply, clockSignal_apply, quadraticEval_apply, Finset.sum_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [clockSeed, bankClock, Pi.smul_apply, smul_eq_mul]
    calc
      _ = (seed z A (p i))⁻¹ * seed z A (p i) * ((clock z A (p i))^j.val * q j) := by ring
      _ = _ := by rw [inv_mul_cancel₀ (hg i), one_mul]
  change interpolate _ h (dividedRead z A p (clockSignal z A q)) = q
  rw [he, interpolate_eval]

/-- The common physical difference of the interpolated banks. -/
def traceDifference (h : LiteralBanks z A) : (Fin 8 → K) →ₗ[K] (Fin 3 → K) :=
  trace z A rearStage h.rearDistinct - trace z A frontStage h.frontDistinct

/-- The actual grade-two paid annihilator maps to a line: the three-parameter
physical clock signal is injective and is entirely in the kernel of the
bank-difference. This is not a matrix-rank premise. -/
theorem difference_range_finrank_le_one (ho : HasOrder 7 A b)
    (ha : A.IsLowerTriangular) (hn : ∀ i, A i i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (h : LiteralBanks z A) :
    finrank K ((traceDifference h).comp (paidSpace A b).subtype).range ≤ 1 := by
  let V := paidSpace A b
  let T := (traceDifference h).comp V.subtype
  let sig : (Fin 3 → K) →ₗ[K] V := (clockSignal z A).codRestrict V (fun q => by
    rw [clockSignal_apply]
    exact V.sum_mem fun j _ => V.smul_mem _ (clockSeed_mem ho z j))
  have si : Function.Injective sig := by
    intro q r eq
    have hv := congrArg (fun v : V => trace z A frontStage h.frontDistinct (v : Fin 8 → K)) eq
    change trace z A frontStage h.frontDistinct (clockSignal z A q) =
      trace z A frontStage h.frontDistinct (clockSignal z A r) at hv
    simpa only [trace_signal frontStage h.frontDistinct h.frontNonzero] using hv
  have sk : sig.range ≤ T.ker := by
    rintro _ ⟨q,rfl⟩
    apply LinearMap.mem_ker.mpr
    change trace z A rearStage h.rearDistinct (clockSignal z A q) -
      trace z A frontStage h.frontDistinct (clockSignal z A q) = 0
    rw [trace_signal rearStage h.rearDistinct h.rearNonzero,
      trace_signal frontStage h.frontDistinct h.frontNonzero, sub_self]
  have h3 : finrank K sig.range = 3 := by
    rw [LinearMap.finrank_range_of_inj si, Module.finrank_fin_fun]
  have hk := Submodule.finrank_mono sk
  rw [h3] at hk
  have h4 : finrank K V ≤ 4 := paidSpace_rank_le ho ha hn hb
  have hsum := LinearMap.finrank_range_add_finrank_ker T
  change finrank K T.range ≤ 1
  omega

/-- The actual terminal seed used to scale the rear normalized profile. -/
abbrev endScale (z : K) (A : Matrix (Fin 8) (Fin 8) K) : K := seed z A (rearStage 0)

/-- Interpolants `A_F³,A_F⁴,q_F`, in the literal front bank. -/
def frontProfiles (h : LiteralBanks z A) : Fin 3 → (Fin 3 → K) :=
  ![trace z A frontStage h.frontDistinct (leg3 z A),
    trace z A frontStage h.frontDistinct (leg4 z A),
    trace z A frontStage h.frontDistinct (seedSquare z A)]

/-- Interpolants `A_R³,A_R⁴,q_R`, in the literal reflected bank with its
known terminal seed factored out. -/
def rearProfiles (h : LiteralBanks z A) : Fin 3 → (Fin 3 → K) :=
  ![endScale z A • trace z A rearStage h.rearDistinct (leg3 z A),
    endScale z A • trace z A rearStage h.rearDistinct (leg4 z A),
    (endScale z A)⁻¹ • trace z A rearStage h.rearDistinct (seedSquare z A)]

/-- The actual three columns `A_R³-σ A_F³`, `A_R⁴-σ A_F⁴`, `q_F-σ q_R`. -/
def pencilColumns (h : LiteralBanks z A) : Fin 3 → (Fin 3 → K) :=
  ![rearProfiles h 0 - endScale z A • frontProfiles h 0,
    rearProfiles h 1 - endScale z A • frontProfiles h 1,
    frontProfiles h 2 - endScale z A • rearProfiles h 2]

/-- The normalized terminal-bank seed really evaluates to the seed divided
by the literal terminal seed on each of its three rows. -/
theorem evaluate_rear_seed_profile (h : LiteralBanks z A) :
    quadraticEval (bankClock z A rearStage) (rearProfiles h 2) =
      fun i => (endScale z A)⁻¹ * seed z A (rearStage i) := by
  change quadraticEval (bankClock z A rearStage)
    ((endScale z A)⁻¹ • trace z A rearStage h.rearDistinct (seedSquare z A)) = _
  rw [map_smul, evaluate_trace_square rearStage h.rearDistinct h.rearNonzero]
  rfl

/-- Exterior determinant of the three coefficient columns in the order
`1,X,X²`. -/
def det3Vec (a b c : Fin 3 → K) : K :=
  a 0*(b 1*c 2-b 2*c 1)-a 1*(b 0*c 2-b 2*c 0)+a 2*(b 0*c 1-b 1*c 0)

private lemma det3_of_wedge_zero (w a p : Fin 3 → K)
    (h : ∀ i j, w i*p j-w j*p i=0) : det3Vec w a p = 0 := by
  calc
    _ = a 1*(w 0*p 2-w 2*p 0)-a 2*(w 0*p 1-w 1*p 0)-a 0*(w 1*p 2-w 2*p 1) := by
      unfold det3Vec
      ring
    _ = 0 := by simp only [h, mul_zero, sub_zero]

private lemma det3_projectionShift (q r a d : Fin 3 → K) (s : K) :
    det3Vec (q-s • r) r (a-s • d) = det3Vec q r a-s*det3Vec q r d := by
  simp only [det3Vec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

variable [CharZero K]

/-- Each actual pencil column is in the image line of the graded annihilator;
the Legendre memberships follow directly from rooted order seven. -/
theorem pencilColumns_mem_range (ho : HasOrder 7 A b) (h : LiteralBanks z A) (j : Fin 3) :
    pencilColumns h j ∈ ((traceDifference h).comp (paidSpace A b).subtype).range := by
  let T := (traceDifference h).comp (paidSpace A b).subtype
  change pencilColumns h j ∈ T.range
  fin_cases j
  · change endScale z A • trace z A rearStage h.rearDistinct (leg3 z A) -
      endScale z A • trace z A frontStage h.frontDistinct (leg3 z A) ∈ T.range
    rw [← smul_sub]
    exact T.range.smul_mem _ ⟨⟨leg3 z A, leg3_mem ho z⟩, rfl⟩
  · change endScale z A • trace z A rearStage h.rearDistinct (leg4 z A) -
      endScale z A • trace z A frontStage h.frontDistinct (leg4 z A) ∈ T.range
    rw [← smul_sub]
    exact T.range.smul_mem _ ⟨⟨leg4 z A, leg4_mem ho z⟩, rfl⟩
  · change trace z A frontStage h.frontDistinct (seedSquare z A) - endScale z A •
      ((endScale z A)⁻¹ • trace z A rearStage h.rearDistinct (seedSquare z A)) ∈ T.range
    rw [smul_smul, mul_inv_cancel₀ (h.rearNonzero 0), one_smul, ← neg_sub]
    exact T.range.neg_mem ⟨⟨seedSquare z A, seedSquare_mem ho z⟩, rfl⟩

/-- Actual native order-seven ingress to the six-border rank-one condition.
No equality of polynomial profiles or matrix-rank assumptions are inputs. -/
theorem actual_pencil_rank_le_one (ho : HasOrder 7 A b)
    (ha : A.IsLowerTriangular) (hn : ∀ i, A i i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (h : LiteralBanks z A) : finrank K (Submodule.span K (Set.range (pencilColumns h))) ≤ 1 := by
  apply le_trans _ (difference_range_finrank_le_one ho ha hn hb h)
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact pencilColumns_mem_range ho h j

/-- Every literal two-by-two minor of the actual quadratic pencil vanishes. -/
theorem actual_pencil_minors_zero (ho : HasOrder 7 A b)
    (ha : A.IsLowerTriangular) (hn : ∀ i, A i i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (h : LiteralBanks z A) (j k r s : Fin 3) :
    pencilColumns h j r * pencilColumns h k s - pencilColumns h j s * pencilColumns h k r = 0 := by
  let T := (traceDifference h).comp (paidSpace A b).subtype
  let x := pencilColumns h j
  let y := pencilColumns h k
  have hx : x ∈ T.range := pencilColumns_mem_range ho h j
  have hy : y ∈ T.range := pencilColumns_mem_range ho h k
  change x r*y s-x s*y r=0
  by_cases hz : x=0
  · simp [hz]
  have hs : K ∙ x ≤ T.range := (Submodule.span_singleton_le_iff_mem x T.range).mpr hx
  have rank := difference_range_finrank_le_one ho ha hn hb h
  change finrank K T.range ≤ 1 at rank
  have eq : K ∙ x = T.range := Submodule.eq_of_le_of_finrank_le hs (by
    rw [finrank_span_singleton hz]; exact rank)
  have hy' : y ∈ K ∙ x := eq.symm ▸ hy
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hy'
  rw [← hc]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- The arithmetic chronology supplies exactly the two bank-distinctness
inputs. The nonzero stage seed reads are the only further scalar guards. -/
theorem literalBanks_of_arithmetic (u v : K) (hu : u ≠ 0) (hv : v ≠ 0)
    (hF : ∀ i : Fin 3, clock z A (frontStage i) = 1+(i.val:K)*u)
    (hR : ∀ i : Fin 3, clock z A (rearStage i) = z-1-(i.val:K)*v)
    (gF : ∀ i, seed z A (frontStage i) ≠ 0)
    (gR : ∀ i, seed z A (rearStage i) ≠ 0) : LiteralBanks z A := by
  refine ⟨?_,?_,gF,gR⟩
  · intro i j e
    change clock z A (frontStage i) = clock z A (frontStage j) at e
    simp only [hF] at e
    exact Fin.ext (Nat.cast_inj.mp (mul_right_cancel₀ hu (add_left_cancel e)))
  · intro i j e
    change clock z A (rearStage i) = clock z A (rearStage j) at e
    simp only [hR] at e
    have m : (i.val:K)*v = (j.val:K)*v := by
      simpa only [sub_sub_cancel] using congrArg (fun x : K => z-1-x) e
    exact Fin.ext (Nat.cast_inj.mp (mul_right_cancel₀ hv m))

/-- Fraction-free projection of the two paid Legendre columns, in the
common quadratic coefficient variable. No nonalignment hypothesis, no
selected slope, and no division by the pencil parameter are needed. -/
theorem actual_pencil_projection_zero (ho : HasOrder 7 A b)
    (ha : A.IsLowerTriangular) (hn : ∀ i, A i i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (h : LiteralBanks z A) :
    det3Vec (frontProfiles h 2) (rearProfiles h 2) (rearProfiles h 0) *
        det3Vec (frontProfiles h 2) (rearProfiles h 2) (frontProfiles h 1) -
      det3Vec (frontProfiles h 2) (rearProfiles h 2) (rearProfiles h 1) *
        det3Vec (frontProfiles h 2) (rearProfiles h 2) (frontProfiles h 0) = 0 := by
  let f := frontProfiles h
  let g := rearProfiles h
  let s := endScale z A
  have e₀ := det3_of_wedge_zero (pencilColumns h 2) (g 2) (pencilColumns h 0)
    (actual_pencil_minors_zero ho ha hn hb h 2 0)
  have e₁ := det3_of_wedge_zero (pencilColumns h 2) (g 2) (pencilColumns h 1)
    (actual_pencil_minors_zero ho ha hn hb h 2 1)
  change det3Vec (f 2-s • g 2) (g 2) (g 0-s • f 0)=0 at e₀
  change det3Vec (f 2-s • g 2) (g 2) (g 1-s • f 1)=0 at e₁
  rw [det3_projectionShift] at e₀ e₁
  change det3Vec (f 2) (g 2) (g 0)*det3Vec (f 2) (g 2) (f 1) -
      det3Vec (f 2) (g 2) (g 1)*det3Vec (f 2) (g 2) (f 0)=0
  rw [sub_eq_zero.mp e₀, sub_eq_zero.mp e₁]
  ring

#print axioms difference_range_finrank_le_one
#print axioms actual_pencil_rank_le_one
#print axioms actual_pencil_minors_zero
#print axioms actual_pencil_projection_zero
#print axioms literalBanks_of_arithmetic

end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
