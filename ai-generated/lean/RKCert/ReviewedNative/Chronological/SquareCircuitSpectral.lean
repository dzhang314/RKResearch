module

public import RKCert.ReviewedNative.Chronological.SquareCircuitReadout
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! The two spectral identities use the same shifted-clock polynomial
calculus. The first identity follows from the site polynomial; the
second converts a differential annihilator into a Volterra identity. -/

namespace RKResearch.Certified.Graded.SquareCircuit

open Polynomial
open scoped BigOperators Polynomial

noncomputable section
variable {K : Type*} [Field K] [CharZero K]

def shiftedApply (d : ℕ) (H P : K[X]) : K[X] :=
  ∑ m ∈ Finset.range (H.natDegree+1), H.coeff m • (shiftedClock d)^[m] P

theorem sumJet_shiftedApply (d n : ℕ) (S : Finset K) (H P : K[X])
    (hn : n ≤ d) :
    sumJet d S (shiftedApply d H ((primitive^[n]) P)) =
      ∑ x ∈ S, H.eval x * jet (d-n) x P := by
  unfold shiftedApply
  rw [map_sum]
  simp only [map_smul, sumJet_shifted d _ n S P hn, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp only [eval_eq_sum_range, Finset.sum_mul, mul_assoc]

/-- A polynomial vanishing at the sites annihilates the shifted clock
under the summed jet functional. -/
theorem site_annihilator (d : ℕ) (S : Finset K) (H P : K[X])
    (roots : ∀ x ∈ S, H.eval x=0) :
    sumJet d S (shiftedApply d H P)=0 := by
  have h := sumJet_shiftedApply d 0 S H P (Nat.zero_le d)
  simp only [Function.iterate_zero_apply, Nat.sub_zero] at h
  rw [h]
  apply Finset.sum_eq_zero
  intro x hx
  rw [roots x hx, zero_mul]

/-- Differential operator in canonical order: coefficients multiply
on the left of the corresponding derivative. -/
def differentialApply (d : ℕ) (F : ℕ → K[X]) (P : K[X]) : K[X] :=
  ∑ j ∈ Finset.range (d+1), F j * (derivative^[j]) P

/-- Differential annihilators of the ordinary evaluation sum become
shifted-clock/Volterra relations under the d-fold derivative sum. -/
theorem differential_annihilator (d : ℕ) (S : Finset K) (F : ℕ → K[X])
    (P : K[X]) :
    (∑ j ∈ Finset.range (d+1),
      sumJet d S (shiftedApply d (F j) ((primitive^[d-j]) P))) =
      ∑ x ∈ S, (differentialApply d F P).eval x := by
  trans ∑ j ∈ Finset.range (d+1), ∑ x ∈ S, (F j).eval x * jet j x P
  · apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [sumJet_shiftedApply d (d-j) S (F j) P (by omega),
      show d-(d-j)=j by omega]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    simp [differentialApply, eval_finsetSum, eval_mul, jet]

/-- Normal-order tables use delay r and clock degree s; their evaluation
only needs the finite triangle r+s≤d. -/
def tableEval (d : ℕ) (phi : K[X] →ₗ[K] K) (G : K[X]) :
    (ℕ → ℕ → K) →ₗ[K] K where
  toFun c := ∑ r ∈ Finset.range (d+1), ∑ s ∈ Finset.range (d+1-r),
    c r s * phi (X^s * ((primitive^[r]) G))
  map_add' c e := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c e := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum, RingHom.id_apply]

def singleTable (r s : ℕ) : ℕ → ℕ → K :=
  fun i j => if i=r ∧ j=s then 1 else 0

omit [CharZero K] in
theorem tableEval_single (d r s : ℕ) (phi : K[X] →ₗ[K] K) (G : K[X])
    (budget : r+s≤d) :
    tableEval d phi G (singleTable r s) = phi (X^s * ((primitive^[r]) G)) := by
  unfold tableEval
  rw [LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single s]
    · simp [singleTable]
    · intro j _ hne
      simp [singleTable, hne]
    · intro hn
      exact (hn (Finset.mem_range.mpr (by omega))).elim
  · intro i _ hne
    apply Finset.sum_eq_zero
    intro j _
    simp [singleTable, hne]
  · intro hn
    exact (hn (Finset.mem_range.mpr (by omega))).elim

/-- Table of the normal ordering of a shifted clock power followed by
a primitive power. This stores just m+1 terms, not expanded words. -/
def normalTable (d m n : ℕ) : ℕ → ℕ → K :=
  ∑ r ∈ Finset.range (m+1), normalCoeff (K:=K) d m r • singleTable (K:=K) (r+n) (m-r)

theorem normalTable_eval (d m n : ℕ) (phi : K[X] →ₗ[K] K) (G : K[X])
    (budget : m+n≤d) :
    tableEval d phi G (normalTable d m n) = phi ((shiftedClock d)^[m] ((primitive^[n]) G)) := by
  rw [normalTable, map_sum, shiftedClock_normal, map_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have hr' := Finset.mem_range.mp hr
  rw [map_smul, tableEval_single d (r+n) (m-r) phi G (by omega),
    map_smul, normalTerm, Function.iterate_add_apply]

theorem normalTable_clock (d m n s : ℕ) :
    (normalTable d m n 0 s : K) = if n=0 ∧ s=m then 1 else 0 := by
  simp only [normalTable, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, singleTable]
  rw [Finset.sum_eq_single 0]
  · simp [normalCoeff_zero, eq_comm]
  · intro r hr hn
    have h : 0 ≠ r+n := by omega
    simp [h]
  · simp

/-- A polynomial in the shifted clock, with an additional primitive
delay, is represented by this normal-order coefficient table. -/
def shiftedTable (d n : ℕ) (H : K[X]) : ℕ → ℕ → K :=
  ∑ m ∈ Finset.range (H.natDegree+1), H.coeff m • normalTable d m n

theorem shiftedTable_eval (d n : ℕ) (phi : K[X] →ₗ[K] K) (H G : K[X])
    (budget : H.natDegree+n≤d) :
    tableEval d phi G (shiftedTable d n H) =
      phi (shiftedApply d H ((primitive^[n]) G)) := by
  rw [shiftedTable, map_sum, shiftedApply, map_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hm' := Finset.mem_range.mp hm
  rw [map_smul, map_smul, normalTable_eval d m n phi G (by omega)]

theorem shiftedTable_clock (d n s : ℕ) (H : K[X]) :
    shiftedTable d n H 0 s = if n=0 then H.coeff s else 0 := by
  simp only [shiftedTable, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    normalTable_clock]
  by_cases hn : n=0
  · simp only [hn, true_and, ite_true]
    rw [Finset.sum_eq_single s]
    · simp
    · intro m _ hne
      simp [hne.symm]
    · intro h
      have hs : H.natDegree<s := by simpa using h
      simp [coeff_eq_zero_of_natDegree_lt hs]
  · simp [hn]

/-- Normal-order table of a canonical differential annihilator. -/
def differentialTable (d : ℕ) (F : ℕ → K[X]) : ℕ → ℕ → K :=
  ∑ j ∈ Finset.range (d+1), shiftedTable d (d-j) (F j)

theorem differentialTable_eval (d : ℕ) (S : Finset K) (F : ℕ → K[X]) (G : K[X])
    (degree : ∀ j≤d, (F j).natDegree≤j) :
    tableEval d (sumJet d S) G (differentialTable d F) =
      ∑ x ∈ S, (differentialApply d F G).eval x := by
  rw [differentialTable, map_sum, ← differential_annihilator]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  exact shiftedTable_eval d (d-j) (sumJet d S) (F j) G (by have := degree j (by omega); omega)

theorem differentialTable_clock (d s : ℕ) (F : ℕ → K[X]) :
    differentialTable d F 0 s = (F d).coeff s := by
  simp only [differentialTable, Finset.sum_apply, shiftedTable_clock]
  rw [Finset.sum_eq_single d]
  · simp
  · intro j hj hne
    have hj' := Finset.mem_range.mp hj
    exact ite_eq_right (by omega)
  · simp

omit [CharZero K] in
/-- A monic normal-order relation is exactly the required feedback
identity. No division, rank assumption, or spectral argument occurs
in this conversion. -/
theorem recovery_of_tables (d L : ℕ) (phi : K[X] →ₗ[K] K)
    (T : ℕ → ℕ → ℕ → K) (monic : ∀ t, T t 0 d=1)
    (annih : ∀ t G, G.natDegree<L → tableEval d phi G (T t)=0) :
    Recovery d L phi (fun t s => -T t 0 s) (fun t r s => -T t (r+1) s) := by
  intro t G hG
  have h := annih t G hG
  change (∑ r ∈ Finset.range (d+1), ∑ s ∈ Finset.range (d+1-r),
    T t r s * phi (X^s * ((primitive^[r]) G)))=0 at h
  rw [Finset.sum_range_succ'] at h
  simp only [Nat.add_sub_add_right, Nat.sub_zero, Function.iterate_zero_apply] at h
  have h0 : (∑ s ∈ Finset.range (d+1), T t 0 s * phi (X^s * G)) =
      (∑ s ∈ Finset.range d, T t 0 s * phi (X^s * G)) + phi (X^d * G) := by
    rw [Finset.sum_range_succ, monic t, one_mul]
  rw [h0] at h
  unfold localFeedback
  simp only [neg_mul, Finset.sum_neg_distrib]
  linear_combination h

/-- Combine the site relation and the differential relation to obtain
the monic feedback polynomial. The free scalar parameter may vary by
batch without changing the argument. -/
theorem spectral_recovery (d L : ℕ) (S : Finset K) (H : K[X]) (F : ℕ → K[X])
    (e c : ℕ → K) (hdegree : H.natDegree≤d)
    (fdegree : ∀ j≤d, (F j).natDegree≤j)
    (roots : ∀ x ∈ S, H.eval x=0)
    (annih : ∀ G : K[X], G.natDegree<L →
      (∑ x ∈ S, (differentialApply d F G).eval x)=0)
    (monic : ∀ t, c t*H.coeff d + e t*(F d).coeff d=1) :
    ∃ a : ℕ → ℕ → K, ∃ q : ℕ → ℕ → ℕ → K,
      Recovery d L (sumJet d S) a q ∧
      ∀ t s, a t s=-(c t*H.coeff s + e t*(F d).coeff s) := by
  let T : ℕ → ℕ → ℕ → K :=
    fun t => c t • shiftedTable d 0 H + e t • differentialTable d F
  have hm (t : ℕ) : T t 0 d=1 := by
    simpa [T, shiftedTable_clock, differentialTable_clock, smul_eq_mul] using monic t
  have ha (t : ℕ) (G : K[X]) (hg : G.natDegree<L) :
      tableEval d (sumJet d S) G (T t)=0 := by
    dsimp only [T]
    rw [map_add, map_smul, map_smul, shiftedTable_eval _ _ _ _ _ (by omega),
      differentialTable_eval d S F G fdegree, annih G hg, smul_zero, add_zero]
    simp [site_annihilator d S H G roots]
  refine ⟨fun t s => -T t 0 s, fun t r s => -T t (r+1) s,
    recovery_of_tables d L (sumJet d S) T hm ha, ?_⟩
  intro t s
  simp [T, shiftedTable_clock, differentialTable_clock, smul_eq_mul]

/-- The complete pre-diagonalization circuit from a site annihilator
and a canonical differential annihilator. This exposes both the word
realization and the exact diagonal-block polynomials. -/
theorem exists_spectral_square_state_circuit {d W N L n : ℕ}
    (S : Finset K) (hcard : S.card=d) (H : K[X]) (F : ℕ → K[X])
    (e c : ℕ → K) (hdegree : H.natDegree≤d)
    (fdegree : ∀ j≤d, (F j).natDegree≤j)
    (roots : ∀ x ∈ S, H.eval x=0)
    (annih : ∀ G : K[X], G.natDegree<L →
      (∑ x ∈ S, (differentialApply d F G).eval x)=0)
    (monic : ∀ t, c t*H.coeff d + e t*(F d).coeff d=1)
    (budget : N+W ≤ L+d+1) (window : W=n+2*d) (degree : N+n≤d*(d+1)) :
    ∃ a : ℕ → ℕ → K, ∃ q : ℕ → ℕ → ℕ → K,
      (∀ t s, a t s=-(c t*H.coeff s + e t*(F d).coeff s)) ∧
      ∃ D : (Fin W → Fin d → K) →ₗ[K] K[X],
        ∀ P : K[X], P.natDegree<N → ∀ bs : List Bool, bs.length≤n →
          D (finiteWord d W a q bs (inputMap d W (sumJet d S) P)) =
            modelWord primitive (fun P => X*P) bs P := by
  obtain ⟨a,q,rec,ha⟩ := spectral_recovery d L S H F e c hdegree fdegree roots annih monic
  obtain ⟨D,hD⟩ := exists_square_state_circuit S hcard a q rec budget window degree
  exact ⟨a,q,ha,D,hD⟩

end
end RKResearch.Certified.Graded.SquareCircuit
