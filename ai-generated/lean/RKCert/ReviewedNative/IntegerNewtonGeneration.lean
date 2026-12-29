module
public import RKCert.ReviewedNative.IntegerNewtonRecursion
public import Mathlib.RingTheory.Binomial
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section
namespace RKResearch.Certified.IntegerNewtonGeneration
open IntegerNewtonDifference IntegerNewtonMatrix IntegerNewtonRecursion
open scoped Classical BigOperators Matrix Polynomial
noncomputable section

/-- The usual Stirling expansion is a polynomial identity, so it
holds for negative as well as nonnegative integer abscissae. -/
theorem stirling_poly (k : ℕ) :
    (Polynomial.X : ℤ[X])^k =
      ∑ j ∈ Finset.range (k+1),
        Polynomial.C (Nat.stirlingSecond k j : ℤ)*descPochhammer ℤ j := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.Infinite.mono _ (Set.infinite_range_of_injective (f:=fun n:ℕ=>(n:ℤ)) Nat.cast_injective)
  rintro _ ⟨n,rfl⟩
  change ((Polynomial.X:ℤ[X])^k).eval (n:ℤ) = _
  simp only [Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C]
  simp_rw [Polynomial.eval_eq_smeval,Polynomial.descPochhammer_smeval_eq_descFactorial]
  exact_mod_cast Nat.pow_eq_sum_stirlingSecond_mul_descFactorial n k

theorem binomial_power_newton {R : Type*} [CommRing R] [BinomialRing R] (x : R) (b : ℕ) :
    x^b = ∑ a ∈ Finset.range (b+1),
      Ring.choose x a * ((Nat.stirlingSecond b a * a.factorial : ℕ):R) := by
  have he := congrArg ((Polynomial.aeval x : ℤ[X] →ₐ[ℤ] R)) (stirling_poly b)
  simp only [map_pow,Polynomial.aeval_X,map_sum,map_mul,Polynomial.aeval_C] at he
  simp_rw [Polynomial.aeval_eq_smeval, Ring.descPochhammer_eq_factorial_smul_choose, nsmul_eq_mul] at he
  rw [he]
  apply Finset.sum_congr rfl
  intro a _
  push_cast
  ring

theorem integer_power_newton (x : ℤ) (b : ℕ) :
    x^b = ∑ a ∈ Finset.range (b+1),
      Ring.choose x a * ((Nat.stirlingSecond b a * a.factorial : ℕ):ℤ) := binomial_power_newton x b

variable {ι : Type*} [Fintype ι]

def binomialCoefficientRing {R : Type*} [CommRing R] [BinomialRing R] (x : ι→R) (a : ι→ℕ) : R :=
  ∏ i,Ring.choose (x i) (a i)

def binomialCoefficient (x : ι→ℤ) (a : ι→ℕ) : ℤ := binomialCoefficientRing x a

theorem monomial_newton_ring {R : Type*} [CommRing R] [BinomialRing R] (m : ι→ι→ℕ) (hm : Function.Injective m)
    (b : ι→ℕ) (hb : ∀ a : ι→ℕ,(∀ i,a i≤b i)→∃ t,m t=a)
    (x : ι→R) :
    (∏ i,x i^b i) = ∑ t,binomialCoefficientRing x (m t) * monomialDifference (m t) b := by
  classical
  let S : Finset ι := Finset.univ.filter (fun t=>∀ i,m t i≤b i)
  have he : ∑ t∈S,binomialCoefficientRing x (m t)*monomialDifference (m t) b =
      ∑ t,binomialCoefficientRing x (m t)*monomialDifference (m t) b := by
    apply Finset.sum_subset (Finset.subset_univ S)
    intro t _ ht
    have hn : ¬∀ i,m t i≤b i := by simpa [S] using ht
    push_neg at hn
    rw [monomialDifference_zero _ _ hn,mul_zero]
  rw [←he]
  simp_rw [binomial_power_newton]
  simp_rw [←Fin.sum_univ_eq_sum_range]
  rw [Fintype.prod_sum (fun i (j : Fin (b i+1)) => Ring.choose (x i) j.val *
    ((Nat.stirlingSecond (b i) j.val * j.val.factorial : ℕ):R))]
  symm
  apply Finset.sum_bij (fun t ht (i:ι) => (⟨m t i,Nat.lt_succ_of_le
    ((Finset.mem_filter.mp (show t∈Finset.univ.filter (fun u=>∀ i,m u i≤b i) from ht)).2 i)⟩ : Fin (b i+1)))
  · intro t ht
    exact Finset.mem_univ _
  · intro t ht u hu heq
    apply hm
    funext i
    exact congrArg Fin.val (congrFun heq i)
  · intro a _
    obtain ⟨t,ht⟩ := hb (fun i=>(a i).val) (fun i=>Nat.le_of_lt_succ (a i).isLt)
    have hts : t∈S := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ t,?_⟩
      intro i
      rw [congrFun ht i]
      exact Nat.le_of_lt_succ (a i).isLt
    refine ⟨t,hts,?_⟩
    funext i
    apply Fin.ext
    exact congrFun ht i
  · intro t _
    rw [binomialCoefficientRing,monomialDifference_eq,←Finset.prod_mul_distrib]

theorem monomial_newton (m : ι→ι→ℕ) (hm : Function.Injective m)
    (b : ι→ℕ) (hb : ∀ a : ι→ℕ,(∀ i,a i≤b i)→∃ t,m t=a)
    (x : ι→ℤ) :
    (∏ i,x i^b i) = ∑ t,binomialCoefficient x (m t) * monomialDifference (m t) b := monomial_newton_ring m hm b hb x

/-- The extension of any integer linear combination of transformed
stage rows, followed by the root-product operation, is an integer
linear combination of those same transformed rows. -/
theorem root_newton_ring {R : Type*} [CommRing R] [BinomialRing R] (m : ι→ι→ℕ) (r : ι→ℕ) (p : ℕ)
    (hm : Function.Injective m) (hclosed : ∀ t (x : ι→ℕ), (∀ i,x i≤m t i)→∃ u,m u=x)
    (hcomplete : ∀ a : ι→ℕ,weightedOrder r a≤p →∃ t,m t=a)
    (hpaid : ∀ t,weightedOrder r (m t)≤p)
    (W B : Matrix ι ι R)
    (hB : B = differenceMatrix m * W)
    (hW : ∀ t w,W t w = ∏ v,(∑ u,stageMatrix m t u * W u v)^m w v)
    (hzero : ∀ i j,i≠j → r j≤r i → B i j=0)
    (x : ι→R) (w : ι) :
    (∏ i,(∑ j,x j*B j i)^m w i) =
      ∑ t,binomialCoefficientRing x (m t)*B t w := by
  classical
  have he : (∏ i,(∑ j,x j*B j i)^m w i) =
      ∑ f : Slots m w → ι,(∏ k,B (f k) k.1) * ∏ i,x i^occurrences f i := by
    conv_lhs => rw [←slots_occurrences m w,prod_occurrences]
    rw [Fintype.prod_sum (fun (k : Slots m w) (j : ι) => x j*B j k.1)]
    apply Finset.sum_congr rfl
    intro f _
    rw [prod_occurrences,←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro k _
    ring
  rw [he]
  have hsum : (∑ t,binomialCoefficientRing x (m t)*B t w) =
      ∑ t,binomialCoefficientRing x (m t) * ∑ f : Slots m w → ι,
        (∏ k,B (f k) k.1)*monomialDifference (m t) (occurrences f) := by
    apply Finset.sum_congr rfl
    intro t _
    rw [←transformed_recursion_ring m hm hclosed W B hB hW t w]
  rw [hsum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  by_cases hf : ∏ k,B (f k) k.1=0
  · rw [hf,zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro t _
    rw [zero_mul,mul_zero]
  · have hw : weightedOrder r (occurrences f)≤weightedOrder r (m w) := by
      rw [weight_occurrences]
      conv_rhs => rw [←slots_occurrences m w,weight_occurrences]
      apply Finset.sum_le_sum
      intro k _
      by_contra! hn
      exact hf (Finset.prod_eq_zero (Finset.mem_univ k)
        (hzero (f k) k.1 (by intro heq; rw [heq] at hn; omega) hn.le))
    rw [monomial_newton_ring m hm (occurrences f) (fun a ha=>hcomplete a
      ((Finset.sum_le_sum (fun i _=>Nat.mul_le_mul_left (r i) (ha i)) :
        weightedOrder r a≤weightedOrder r (occurrences f)).trans (hw.trans (hpaid w)))) x,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    ring

theorem root_newton (m : ι→ι→ℕ) (r : ι→ℕ) (p : ℕ)
    (hm : Function.Injective m) (hclosed : ∀ t (x : ι→ℕ), (∀ i,x i≤m t i)→∃ u,m u=x)
    (hcomplete : ∀ a : ι→ℕ,weightedOrder r a≤p →∃ t,m t=a)
    (hpaid : ∀ t,weightedOrder r (m t)≤p)
    (W B : Matrix ι ι ℤ)
    (hB : B = differenceMatrix m * W)
    (hW : ∀ t w,W t w = ∏ v,(∑ u,stageMatrix m t u * W u v)^m w v)
    (hzero : ∀ i j,i≠j → r j≤r i → B i j=0)
    (x : ι→ℤ) (w : ι) :
    (∏ i,(∑ j,x j*B j i)^m w i) =
      ∑ t,binomialCoefficient x (m t)*B t w :=
  root_newton_ring m r p hm hclosed hcomplete hpaid W B hB hW hzero x w


end
end RKResearch.Certified.IntegerNewtonGeneration
