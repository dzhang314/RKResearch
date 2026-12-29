module
public import RKCert.ReviewedNative.NilpotentFeedback

@[expose] public section
namespace RKResearch.Certified.QuotientFeedback
open RKResearch FiniteRootedTree FilteredShift AlgebraSampling NilpotentFeedback
open scoped Matrix FiniteRootedTree BigOperators Classical
noncomputable section
variable {K B S : Type*} [Field K] [CommRing B] [Algebra K B]
  [CommRing S] [Algebra K S]

/-- The graph of a compatible algebra quotient identifies the full target
with the second component of the existing product-feedback construction.
No algebra splitting (or multiplicative section) is needed. -/
theorem graph_weight (q : B →ₐ[K] S) (D : B →ₗ[K] B) (E : S →ₗ[K] S)
    (G : S →ₗ[K] B) (T : B →ₗ[K] B)
    (hq : ∀ x, q (D x) = E (q x))
    (hD : ∀ x, D x = G (q x) + T x) (t : FiniteRootedTree) :
    algebraWeight (feedbackOp E G T) t = (q (algebraWeight D t), algebraWeight D t) := by
  induction t with
  | leaf => exact Prod.ext (map_one q).symm rfl
  | butcherProduct t u ht hu =>
    change algebraWeight (feedbackOp E G T) t *
      feedbackOp E G T (algebraWeight (feedbackOp E G T) u) = _
    rw [ht,hu]
    apply Prod.ext
    · change q (algebraWeight D t) * E (q (algebraWeight D u)) =
        q (algebraWeight D t * D (algebraWeight D u))
      rw [map_mul,hq]
    · change algebraWeight D t * (G (q (algebraWeight D u)) + T (algebraWeight D u)) =
        algebraWeight D t * D (algebraWeight D u)
      rw [← hD]

section Perfect
variable [Infinite K] [PerfectField K] [FiniteDimensional K B] [Nontrivial B]

/-- Linear overhead for ideal-nilpotent feedback over any compatible
quotient already realized by an explicit prefix tableau. -/
theorem exists_erk_quotient_feedback (H : ℕ) :
    ∃ c : ℕ, 0 < c ∧ ∀ (q : B →ₐ[K] S) (D : B →ₗ[K] B) (E : S →ₗ[K] S)
      (G : S →ₗ[K] B) (T : B →ₗ[K] B),
      (∀ x, q (D x) = E (q x)) →
      (∀ x, D x = G (q x) + T x) →
      (∀ p s : ℕ, 0 < p → ∀ (A : Matrix (Fin s) (Fin s) K),
      (∀ i j, i ≤ j → A i j = 0) →
      (∀ out : S →ₗ[K] K, ∃ b, ∀ t : FiniteRootedTree, t.order.val ≤ p →
        b ⬝ᵥ Φ t A = out (algebraWeight E t)) →
      (∃ J : ℕ → Ideal B, J 0 = ⊤ ∧ J H = ⊥ ∧
        ∀ n v, v ∈ J n → T v ∈ J (n+1)) →
      ∃ A' : Matrix (Fin (s+c*p)) (Fin (s+c*p)) K,
        (∀ i j, i ≤ j → A' i j = 0) ∧
        ∀ out : B →ₗ[K] K, ∃ b, ∀ t : FiniteRootedTree, t.order.val ≤ p →
          b ⬝ᵥ Φ t A' = out (algebraWeight D t)) := by
  obtain ⟨c,hc,h⟩ := exists_erk_feedback_linear_overhead (K:=K) (B:=S) (S:=B) H
  refine ⟨c,hc,fun q D E G T hq hD p s hp A hA hout hJ => ?_⟩
  obtain ⟨A',hA',hout'⟩ := h E G T p hp s A hA hout hJ
  refine ⟨A',hA',fun out => ?_⟩
  obtain ⟨b,hb⟩ := hout' (out.comp (LinearMap.snd K S B))
  refine ⟨b,fun t ht => ?_⟩
  rw [hb t ht,graph_weight q D E G T hq hD t]
  rfl

end Perfect

/-- A linear section suffices for the feedback decomposition. Its
multiplicativity is not used. The quotient map commutes with the extension. -/
theorem section_decomposition (q : B →ₐ[K] S) (D : B →ₗ[K] B) (E : S →ₗ[K] S)
    (L : S →ₗ[K] B) (hL : ∀ y, q (L y) = y)
    (hq : ∀ x, q (D x) = E (q x)) :
    let T := D - (L.comp E).comp q.toLinearMap
    (∀ x, D x = (L.comp E) (q x) + T x) ∧
      ∀ x, q (T x) = 0 := by
  dsimp
  refine ⟨fun x => ?_,fun x => ?_⟩
  · simp
  · simp [hL,hq]

section Perfect
variable [Infinite K] [PerfectField K] [FiniteDimensional K B] [Nontrivial B]

omit [Infinite K] [PerfectField K] in
/-- A split quotient costs only d*p stages independently of the extension. -/
theorem exists_erk_split_quotient (d : ℕ)
    (E : (Fin d → K) →ₗ[K] (Fin d → K)) (p : ℕ) (hp : 0 < p) :
    ∃ A : Matrix (Fin (d*p)) (Fin (d*p)) K,
      (∀ i j, i ≤ j → A i j = 0) ∧
      ∀ out : (Fin d → K) →ₗ[K] K, ∃ b, ∀ t : FiniteRootedTree, t.order.val ≤ p →
        b ⬝ᵥ Φ t A = out (algebraWeight E t) := by
  have h := exists_erk_from_samples_uniform (J:=fun _ : Fin p => Fin d) E
    (fun _ => E) (fun _ => LinearMap.id) hp
    (fun i t ht => PrefixLayers.sampleWeight_self E t)
  have hcard : (∑ _ : Fin p, Fintype.card (Fin d)) = d*p := by simp [Nat.mul_comm]
  rwa [hcard] at h

/-- Split quotient with ideal-nilpotent feedback gives linear ERK width. -/
theorem exists_erk_split_quotient_linear (H d : ℕ) :
    ∃ c : ℕ, 0 < c ∧ ∀ (q : B →ₐ[K] (Fin d → K)) (D : B →ₗ[K] B)
      (E : (Fin d → K) →ₗ[K] (Fin d → K)) (G : (Fin d → K) →ₗ[K] B) (T : B →ₗ[K] B),
      (∀ x, q (D x) = E (q x)) →
      (∀ x, D x = G (q x) + T x) →
      (∃ J : ℕ → Ideal B, J 0 = ⊤ ∧ J H = ⊥ ∧
        ∀ n v, v ∈ J n → T v ∈ J (n+1)) →
      ∀ p : ℕ, 0 < p →
      ∃ A : Matrix (Fin (c*p)) (Fin (c*p)) K,
        (∀ i j, i ≤ j → A i j = 0) ∧
        ∀ out : B →ₗ[K] K, ∃ b, ∀ t : FiniteRootedTree, t.order.val ≤ p →
          b ⬝ᵥ Φ t A = out (algebraWeight D t) := by
  obtain ⟨c,hc,h⟩ := exists_erk_quotient_feedback (K:=K) (B:=B) (S:=Fin d → K) H
  refine ⟨d+c,by omega,fun q D E G T hq hD hJ p hp => ?_⟩
  obtain ⟨A,hA,hout⟩ := exists_erk_split_quotient d E p hp
  rw [Nat.add_mul]
  exact h q D E G T hq hD p (d*p) hp A hA hout hJ

/-- The same criterion for D shifted by a scalar yields linear common-diagonal width. -/
theorem exists_sdirk_split_quotient_linear (H d : ℕ) :
    ∃ c : ℕ, 0 < c ∧ ∀ (q : B →ₐ[K] (Fin d → K)) (D : B →ₗ[K] B)
      (a : K) (E : (Fin d → K) →ₗ[K] (Fin d → K))
      (G : (Fin d → K) →ₗ[K] B) (T : B →ₗ[K] B),
      (∀ x, q ((D-a • LinearMap.id : B →ₗ[K] B) x) = E (q x)) →
      (∀ x, (D-a • LinearMap.id : B →ₗ[K] B) x = G (q x) + T x) →
      (∃ J : ℕ → Ideal B, J 0 = ⊤ ∧ J H = ⊥ ∧
        ∀ n v, v ∈ J n → T v ∈ J (n+1)) →
      ∀ p : ℕ, 0 < p →
      ∃ A : Matrix (Fin (c*p)) (Fin (c*p)) K,
        (∀ i j, i < j → A i j = 0) ∧ (∀ i, A i i = a) ∧
        ∀ out : B →ₗ[K] K, ∃ b, ∀ t : FiniteRootedTree, t.order.val ≤ p →
          b ⬝ᵥ Φ t A = out (algebraWeight D t) := by
  obtain ⟨c,hc,h⟩ := exists_erk_split_quotient_linear (K:=K) (B:=B) H d
  refine ⟨c,hc,fun q D a E G T hq hD hJ p hp => ?_⟩
  obtain ⟨A,hA,hout⟩ := h q (D-a • LinearMap.id) E G T hq hD hJ p hp
  refine ⟨A+a • 1,?_,?_,fun out => ?_⟩
  · intro i j hij
    simp [hA i j hij.le,Matrix.one_apply_ne hij.ne]
  · intro i
    simp [hA i i le_rfl]
  · obtain ⟨b,hb⟩ := hout out
    exact ⟨b,fun t ht => by
      simpa [sub_add_cancel] using algebra_tableau_prefix_shift (D-a • LinearMap.id) out A b p a hb t ht⟩

end Perfect
end
end RKResearch.Certified.QuotientFeedback
