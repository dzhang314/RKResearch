module

public import RKCert.ReviewedNative.OrderedNodalGain
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Causal Hermite gain with a finite payment
This is the bounded-denominator version of the existing Hermite kernel
and both gain orientations. The only derivative calls have degree at
most twice the requested rank gain. -/
namespace RKResearch.Certified.Graded.ERK8PaidField

open RKResearch Polynomial Module RKCert.Endpoint
open scoped Matrix Classical

section Primitives
variable {K ι : Type*} [Field K] [Fintype ι] {A : Matrix ι ι K} {b : ι→K} {p : ℕ}

theorem primitive_defect_paid (ho : HasOrder p A b) (P : K[X]) {q : ℕ}
    (hp : P.natDegree≤q) (pay : q+1≤p) :
    mat A (evalNodes A P)-evalNodes A (primitive P)∈zeroSpace A (q+1) := by
  let D : K[X] →ₗ[K] (ι→K) := (mat A).comp (evalNodes A)-(evalNodes A).comp primitive
  have mono (n:ℕ) (hn:n≤q) (a:K) :
      D (monomial n a)∈zeroSpace A (q+1) := by
    have unit : ((n+1:ℕ):K)≠0 := (ho.natCast_isUnit (by omega) (by omega)).ne_zero
    have h : ((n+1:ℕ):K) • mat A (fun i=>(nodes A i)^n) -
      (fun i=>(nodes A i)^(n+1))∈zeroSpace A (n+1) := monomialStageDefect_mem A n
    have old := (zeroSpace A (n+1)).smul_mem (a/((n+1:ℕ):K)) h
    rw [smul_sub,smul_smul,div_mul_cancel₀ _ unit] at old
    apply zeroSpace_mono A (by omega : n+1≤q+1)
    change (mat A) (evalNodes A (monomial n a))-evalNodes A (primitive (monomial n a))∈_
    rw [primitive_monomial,evalNodes_monomial,evalNodes_monomial,map_smul,normTree_clockTree,normTree_clockTree]
    exact old
  change D P∈_
  rw [P.as_sum_range' (q+1) (by omega),map_sum]
  exact (zeroSpace A (q+1)).sum_mem (fun n hn=>mono n (by have :=Finset.mem_range.mp hn;omega) _)

end Primitives

noncomputable section
variable {K : Type*} [Field K]

theorem primitive_derivative_paid {P : K[X]}
    (unit : ∀ n : ℕ, 0<n → n≤P.natDegree+1 → (n:K)≠0) :
    (primitive P).derivative=P := by
  ext j
  rw [Polynomial.coeff_derivative, primitive_coeff_succ]
  by_cases h : j ≤ P.natDegree
  · have nz := unit (j+1) (by omega) (by omega)
    simpa only [Nat.cast_add, Nat.cast_one] using div_mul_cancel₀ (P.coeff j) nz
  · have e : P.coeff j=0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [e,zero_div,zero_mul]

theorem nodal_primitive_zero_paid (S : Finset K) {z : K} (hz : z ∉ S)
    (Q : K[X]) (hdeg : Q.natDegree < S.card)
    (unit : ∀ n : ℕ, 0<n → n≤2*S.card → (n:K)≠0)
    (obs : ∀ a ∈ S, a ≠ 0 → (primitive (nodalHull S * Q)).IsRoot a)
    (obsZ : (primitive (nodalHull S * Q)).IsRoot z) : Q=0 := by
  let F := primitive (nodalHull S * Q)
  have degree := natDegree_mul_le (p:=nodalHull S) (q:=Q)
  rw [natDegree_nodalHull] at degree
  have der : F.derivative=nodalHull S*Q :=
    primitive_derivative_paid (fun n pos lt => unit n pos (by omega))
  have hv (a : K) (ha : a ∈ S) : F.IsRoot a := by
    by_cases h : a = 0
    · subst a
      rw [IsRoot,←coeff_zero_eq_eval_zero,show F=primitive (nodalHull S*Q) from rfl,
        primitive_coeff_zero]
    · exact obs a ha h
  have hd (a : K) (ha : a ∈ S) : F.derivative.IsRoot a := by
    rw [der]
    simp [IsRoot,nodalHull_eval_of_mem ha]
  have hdiv := nodalHull_sq_extra_dvd S hz hv hd obsZ
  have hF : F.natDegree≤2*S.card :=
    (primitive_natDegree_le degree).trans (by omega)
  have hprod : (nodalHull S^2*(X-C z)).natDegree = 2*S.card+1 := by
    rw [natDegree_mul (pow_ne_zero _ (monic_nodalHull S).ne_zero) (monic_X_sub_C z).ne_zero,
      natDegree_pow,natDegree_nodalHull,natDegree_X_sub_C]
  have zero : F=0 := eq_zero_of_dvd_of_natDegree_lt hdiv (by omega)
  rw [zero,map_zero] at der
  exact (mul_eq_zero.mp der.symm).resolve_left (monic_nodalHull S).ne_zero

variable {s : ℕ}
/-- A common family of simultaneous prefix lifts: Bq is in the block-invariant
space U, Dq is N(Bq) minus one genuine primitive defect of degree at most
2r, and Dq in U forces q to vanish. The same family gives both directions
of the Hermite rank estimate, without choosing unrelated local rows. -/
theorem exists_causal_hermite_family_paid (c v : Fin s → K) (U : Submodule K (Fin s → K))
    (N : (Fin s → K) →ₗ[K] (Fin s → K)) (hN : StrictlyCausal N) (hU : MaskInvariant c U)
    (r : ℕ) (units : ∀ n : ℕ, 0<n → n≤2*r → (n:K)≠0) (hrpos : 0<r) (hcount : r≤(failedNodes c v U s).card) :
    ∃ (m : ℕ), m=r ∧ ∃ (B D : (Fin m → K) →ₗ[K] (Fin s → K)),
      (∀ q, B q ∈ U) ∧
      (∀ q, ∃ P : K[X], P.natDegree+1 ≤ 2*r ∧ D q =
        weightedEval c v (primitive P) - N (weightedEval c v P) + N (B q)) ∧
      (∀ q, D q∈U → q=0) := by
  exact exists_causal_hermite_family_of_primitive c v U N hN hU primitive r
    (fun S z Q hS hz hd => nodal_primitive_zero_paid S hz Q hd (by simpa only [hS] using units))
    hrpos hcount

/-- General outgoing nodal Hermite gain. U need only be node-mask invariant.
Strictness is an actual prefix condition on N. Each primitive defect and N(U)
lies in Z, which also contains U. As soon as r distinct nonzero blocks detect
the base column, at least r new dimensions in Z/U are compulsory. -/
theorem outgoing_nodal_gain_paid (c v : Fin s → K) (U Z : Submodule K (Fin s → K))
    (N : (Fin s → K) →ₗ[K] (Fin s → K)) (hN : StrictlyCausal N) (hU : MaskInvariant c U)
    (hUZ : U≤Z) (hNU : ∀ w∈U, N w∈Z) (r : ℕ) (units : ∀ n : ℕ, 0<n → n≤2*r → (n:K)≠0)
    (hcount : r≤(failedNodes c v U s).card)
    (hprim : ∀ P : K[X], P.natDegree+1 ≤ 2*r →
      N (weightedEval c v P) - weightedEval c v (primitive P) ∈ Z) :
    Module.finrank K U + r ≤ Module.finrank K Z := by
  by_cases hr : r=0
  · simpa [hr] using Submodule.finrank_mono hUZ
  obtain ⟨m,rfl,B,D,hB,hD,hker⟩ :=
    exists_causal_hermite_family_paid c v U N hN hU r units (Nat.pos_of_ne_zero hr) hcount
  apply finrank_add_of_independent_mod hUZ D _ hker
  intro q
  obtain ⟨P,hp,he⟩ := hD q
  rw [he]
  exact Z.add_mem (by simpa only [neg_sub] using Z.neg_mem (hprim P hp)) (hNU _ (hB q))

/-- Incoming nodal hull rank, with a merely invariant containing hull W.
The data NV and the primitive defects lie in W; V itself need not be invariant. -/
theorem incoming_nodal_gain_paid (c v : Fin s → K) (V W : Submodule K (Fin s → K))
    (N : (Fin s → K) →ₗ[K] (Fin s → K)) (hN : StrictlyCausal N) (hW : MaskInvariant c W)
    (hVW : V≤W) (hNV : ∀ w∈V, N w∈W) (r : ℕ) (units : ∀ n : ℕ, 0<n → n≤2*r → (n:K)≠0)
    (hcount : r≤(failedNodes c v W s).card)
    (hprim : ∀ P : K[X], P.natDegree+1 ≤ 2*r →
      N (weightedEval c v P) - weightedEval c v (primitive P) ∈ W) :
    Module.finrank K V + r ≤ Module.finrank K W := by
  by_cases hr : r=0
  · simpa [hr] using Submodule.finrank_mono hVW
  obtain ⟨m,rfl,B,D,hB,hD,hker⟩ :=
    exists_causal_hermite_family_paid c v W N hN hW r units (Nat.pos_of_ne_zero hr) hcount
  apply finrank_add_of_independent_mod hVW B hB
  intro q hq
  apply hker
  obtain ⟨P,hp,he⟩ := hD q
  rw [he]
  exact W.add_mem (by simpa only [neg_sub] using W.neg_mem (hprim P hp)) (hNV _ hq)


end
end RKResearch.Certified.Graded.ERK8PaidField
