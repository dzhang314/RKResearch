module
public import RKCert.ReviewedNative.PolynomialTrackingOutput

@[expose] public section
namespace RKResearch.Certified.PolynomialTracking
open RKResearch FiniteRootedTree Polynomial RKResearch.FiniteSeries
open RKResearch.Certified.Graded RKResearch.Certified.HeightUnroll
open RKResearch.Certified.CausalStageMerge RKResearch.Certified.AlgebraSampling
open scoped Matrix FiniteRootedTree BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] {m : ℕ}

omit [CharZero K] in
/-- The primitive discards all sufficiently high monomials, provided
interpolation has enough nodes to distinguish them. -/
theorem primitiveRow_monomial_zero (p d : ℕ) (c : Fin m→K)
    (hc : Function.Injective c) (hp : p≤d) (hd : d<m) (x : K) :
    ∑ j, primitiveRow p c x j*c j^d=0 := by
  have he := sampledPrimitive_eval p c (fun j=>c j^d) x
  have hh := sampledPrimitive_exact p c hc ((X:K[X])^d)
    (lt_of_le_of_lt (natDegree_X_pow_le d) (by simpa using hd))
  simp only [eval_pow,eval_X] at hh
  rw [hh] at he
  have hz : integrate p ((X:K[X])^d)=0 := by
    ext n
    cases n with
    | zero => simp
    | succ n =>
      rw [coeff_integrate_succ]
      by_cases h : n<p
      · rw [ite_eq_left h]
        have hne : n≠d := by omega
        simp [coeff_X_pow,hne]
      · simp [h]
  rw [hz,eval_zero] at he
  exact he.symm

omit [CharZero K] in
/-- A normalized branch is the product of the first normalized weight
and the integrated normalized child, multiplied by its order. -/
theorem normTree_product (A : Matrix (Fin m) (Fin m) K)
    (a u : FiniteRootedTree) (i : Fin m) :
    normTree A (a.butcherProduct u) i =
    normTree A a i * (((u.order:ℕ):K)*(A*ᵥnormTree A u) i) := by
  simp only [normTree,forestFactorial,PNat.mul_coe,Nat.cast_mul,Φ,Pi.mul_apply,
    Pi.smul_apply,smul_eq_mul,Matrix.mulVec_smul]
  ring

/-- Before polynomial aliasing can occur, every normalized weight is
either its exact clock monomial or zero. The zero case occurs when an
integrated child exceeds the truncation degree. -/
theorem primitiveMatrix_normTree_shape (p : ℕ) (c : Fin m→K)
    (hc : Function.Injective c) (t : FiniteRootedTree) (ht : (t.order:ℕ)≤m) :
    normTree (primitiveMatrix p c) t=0 ∨
    normTree (primitiveMatrix p c) t=fun i=>c i^((t.order:ℕ)-1) := by
  induction t with
  | leaf => right; funext i; simp
  | butcherProduct a u ha hu =>
    have htotal : (a.order:ℕ)+(u.order:ℕ)≤m := by simpa only [order,PNat.add_coe] using ht
    have hap := a.order.pos
    have hup := u.order.pos
    rcases ha (by omega) with ha'|ha'
    · left; funext i; rw [normTree_product,ha']; simp
    rcases hu (by omega) with hu'|hu'
    · left; funext i; rw [normTree_product,hu']; simp
    by_cases hpu : (u.order:ℕ)≤p
    · right; funext i
      rw [normTree_product,ha',hu']
      have h := primitiveRow_monomial p c hc ((u.order:ℕ)-1) (by omega) (by omega) (c i)
      have hd : (u.order:ℕ)-1+1=(u.order:ℕ) := by omega
      rw [hd] at h
      have h' : ((u.order:ℕ):K)*((primitiveMatrix p c)*ᵥ(fun j=>c j^((u.order:ℕ)-1))) i=c i^(u.order:ℕ) := h
      rw [h',←pow_add]
      congr 1
      simp only [order,PNat.add_coe]
      omega
    · left; funext i; rw [normTree_product,hu']
      have h := primitiveRow_monomial_zero p ((u.order:ℕ)-1) c hc (by omega) (by omega) (c i)
      have h' : ((primitiveMatrix p c)*ᵥ(fun j=>c j^((u.order:ℕ)-1))) i=0 := h
      simp [h']

/-- All the elementary weights in the paid, discarded grades are
zero, regardless of the chosen quadrature representing the moments. -/
theorem replace_output_zero_grades (p M : ℕ) (c : Fin (m+1)→K)
    (hc : Function.Injective c) (hm : M≤m)
    (b : Fin (m+1)→K) (hb : SameMoments c b (primitiveOutput p c) M)
    (t : FiniteRootedTree) (ht : p < (t.order:ℕ)) (ht' : (t.order:ℕ)≤M+1) :
    unrollOutput b (p-1) ⬝ᵥ Φ t (unroll (primitiveMatrix p c) (p-1))=0 := by
  rw [unroll_elementary]
  split
  · have hnz : ((t.forestFactorial:ℕ):K)≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt t.forestFactorial.pos)
    apply mul_left_cancel₀ hnz
    rw [mul_zero]
    have he : ((t.forestFactorial:ℕ):K)*(b ⬝ᵥ Φ t (primitiveMatrix p c)) =
        b ⬝ᵥ normTree (primitiveMatrix p c) t := by
      simp only [normTree,dotProduct,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [he]
    rcases primitiveMatrix_normTree_shape p c hc t (by omega) with h|h
    · simp [h]
    · rw [h]
      change (∑ j,b j*c j^((t.order:ℕ)-1))=0
      rw [hb _ (by omega)]
      exact primitiveRow_monomial_zero p _ c hc (by omega) (by omega) 1
  · rfl

/-- The vanishing elementary weights survive both the shared-origin
merge and the input-closed terminal restriction. -/
theorem compressed_tracking_zero_grades (p M : ℕ) (c : Fin (m+1)→K)
    (hc : Function.Injective c) (h0 : c 0=0) (hm : M≤m)
    (b : Fin (m+1)→K) (hb : SameMoments c b (primitiveOutput p c) M)
    {s : ℕ} (e : Fin s↪TrackingStage (p-1) m)
    (he : ∀ j : TrackingStage (p-1) m,j.1.val<p-1→j∈Set.range e)
    (hz : ∀ j∉Set.range e,foldedWeights (@redirect (p-1) m) (unrollOutput b (p-1)) j=0)
    (t : FiniteRootedTree) (ht : p < (t.order:ℕ)) (ht' : (t.order:ℕ)≤M+1) :
    let A := (foldedMatrix (@redirect (p-1) m) keep (unroll (primitiveMatrix p c) (p-1))).submatrix e e
    let w := foldedWeights (@redirect (p-1) m) (unrollOutput b (p-1))∘e
    w ⬝ᵥ Φ t A=0 := by
  dsimp only
  let U := unroll (primitiveMatrix p c) (p-1)
  let B := foldedMatrix (@redirect (p-1) m) keep U
  let w := foldedWeights (@redirect (p-1) m) (unrollOutput b (p-1))
  have hclosed (i : Fin s) (j : TrackingStage (p-1) m) (hj : j∉Set.range e) : B (e i) j=0 := by
    apply folded_primitive_strict
    have hn : ¬ j.1.val<p-1 := fun h=>hj (he j h)
    change (e i).1.val≤j.1.val
    have := (e i).1.isLt
    omega
  change (w∘e) ⬝ᵥ Φ t (B.submatrix e e)=0
  rw [StageRestriction.scalar_principal e hclosed w hz]
  change foldedWeights (@redirect (p-1) m) (unrollOutput b (p-1)) ⬝ᵥ Φ t B=0
  rw [dot_foldedWeights,←phi_pullback (unroll_respects_redirect p c h0)]
  exact replace_output_zero_grades p M c hc hm b hb t ht ht'

end
end RKResearch.Certified.PolynomialTracking
