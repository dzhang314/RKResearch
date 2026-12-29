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
  symm
  exact AlgebraCover.map_algebraWeight (q.prod (AlgHom.id K B)) D (feedbackOp E G T)
    (fun x => Prod.ext (hq x) (hD x)) t


section Perfect
variable [Infinite K] [PerfectField K] [FiniteDimensional K B] [Nontrivial B]

/-- Linear overhead for ideal-nilpotent feedback over any compatible
quotient already realized by an explicit prefix tableau. -/
theorem exists_quotient_feedback (r : ℕ → ℕ → Prop)
    (hr : ∀ a b, r a b → a ≤ b) (H : ℕ) :
    ∃ c : ℕ, 0 < c ∧ ∀ (q : B →ₐ[K] S) (D : B →ₗ[K] B) (E : S →ₗ[K] S)
      (G : S →ₗ[K] B) (T : B →ₗ[K] B),
      (∀ x, q (D x) = E (q x)) →
      (∀ x, D x = G (q x) + T x) →
      (∀ p s : ℕ, 0 < p → ∀ (A : Matrix (Fin s) (Fin s) K),
      (∀ i j, r i.val j.val → A i j = 0) →
      (∀ out : S →ₗ[K] K, ∃ b, ∀ t : FiniteRootedTree, t.order.val ≤ p →
        b ⬝ᵥ Φ t A = out (algebraWeight E t)) →
      (∃ J : ℕ → Ideal B, J 0 = ⊤ ∧ J H = ⊥ ∧
        ∀ n v, v ∈ J n → T v ∈ J (n+1)) →
      ∃ A' : Matrix (Fin (s+c*p)) (Fin (s+c*p)) K,
        (∀ i j, r i.val j.val → A' i j = 0) ∧
        ∀ out : B →ₗ[K] K, ∃ b, ∀ t : FiniteRootedTree, t.order.val ≤ p →
          b ⬝ᵥ Φ t A' = out (algebraWeight D t)) := by
  obtain ⟨c,hc,h⟩ := exists_feedback_linear_overhead (K:=K) (B:=S) (S:=B) r hr H
  refine ⟨c,hc,fun q D E G T hq hD p s hp A hA hout hJ => ?_⟩
  obtain ⟨A',hA',hout'⟩ := h E G T p hp s A hA hout hJ
  refine ⟨A',hA',fun out => ?_⟩
  obtain ⟨b,hb⟩ := hout' (out.comp (LinearMap.snd K S B))
  refine ⟨b,fun t ht => ?_⟩
  rw [hb t ht,graph_weight q D E G T hq hD t]
  rfl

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
          b ⬝ᵥ Φ t A' = out (algebraWeight D t)) :=
  exists_quotient_feedback (· ≤ ·) (fun _ _ h => h) H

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


/-- Shifted ideal-nilpotent quotient feedback with a lower-triangular,
not necessarily explicit, upstream realization. Different quotient
extensions may use different scalar shifts. -/
theorem exists_dirk_quotient_feedback (H : ℕ) :
    ∃ c : ℕ, 0 < c ∧ ∀ (q : B →ₐ[K] S) (D : B →ₗ[K] B) (E : S →ₗ[K] S)
      (a : K) (G : S →ₗ[K] B) (T : B →ₗ[K] B),
      (∀ x, q (D x) = E (q x)) →
      (∀ x, (D-a • LinearMap.id : B →ₗ[K] B) x = G (q x) + T x) →
      (∀ p s : ℕ, 0 < p → ∀ (A : Matrix (Fin s) (Fin s) K),
      (∀ i j, i < j → A i j = 0) →
      (∀ out : S →ₗ[K] K, ∃ b, ∀ t : FiniteRootedTree, t.order.val ≤ p →
        b ⬝ᵥ Φ t A = out (algebraWeight E t)) →
      (∃ J : ℕ → Ideal B, J 0 = ⊤ ∧ J H = ⊥ ∧
        ∀ n v, v ∈ J n → T v ∈ J (n+1)) →
      ∃ A' : Matrix (Fin (s+c*p)) (Fin (s+c*p)) K,
        (∀ i j, i < j → A' i j = 0) ∧
        ∀ out : B →ₗ[K] K, ∃ b, ∀ t : FiniteRootedTree, t.order.val ≤ p →
          b ⬝ᵥ Φ t A' = out (algebraWeight D t)) := by
  obtain ⟨c,hc,h⟩ := exists_quotient_feedback (K:=K) (B:=B) (S:=S)
    (· < ·) (fun _ _ h => h.le) H
  refine ⟨c,hc,fun q D E a G T hq hD p s hp A hA hout hJ => ?_⟩
  let A0 := A-a • 1
  have hA0 (i j : Fin s) (hij : i.val < j.val) : A0 i j = 0 := by
    simp [A0,hA i j hij,Matrix.one_apply_ne (show i ≠ j from hij.ne ∘ congrArg Fin.val)]
  have hq0 (x : B) : q ((D-a • LinearMap.id : B →ₗ[K] B) x) =
      (E-a • LinearMap.id : S →ₗ[K] S) (q x) := by simp [hq]
  have hout0 (out : S →ₗ[K] K) : ∃ b, ∀ t : FiniteRootedTree, t.order.val ≤ p →
      b ⬝ᵥ Φ t A0 = out (algebraWeight (E-a • LinearMap.id) t) := by
    obtain ⟨b,hb⟩ := hout out
    refine ⟨b,fun t ht => ?_⟩
    have hshift : E-a • LinearMap.id = E+(-a) • LinearMap.id := by
      ext x; simp [sub_eq_add_neg]
    have hmat : A0 = A+(-a) • 1 := by rw [neg_smul,←sub_eq_add_neg]
    rw [hshift,hmat]
    exact algebra_tableau_prefix_shift E out A b p (-a) hb t ht
  obtain ⟨A',hA',hout'⟩ := h q (D-a • LinearMap.id) (E-a • LinearMap.id)
    G T hq0 hD p s hp A0 hA0 hout0 hJ
  refine ⟨A'+a • 1,?_,fun out => ?_⟩
  · intro i j hij
    simp [hA' i j hij,Matrix.one_apply_ne hij.ne]
  · obtain ⟨b,hb⟩ := hout' out
    exact ⟨b,fun t ht => by
      simpa [sub_add_cancel] using algebra_tableau_prefix_shift (D-a • LinearMap.id) out A' b p a hb t ht⟩

omit [Infinite K] [PerfectField K] [FiniteDimensional K B] [Nontrivial B] in
/-- If the restriction to the kernel is scalar, the shifted extension
factors linearly through the quotient. -/
theorem shifted_kernel_factor (q : B →ₐ[K] S) (D : B →ₗ[K] B)
    (a : K) (L : S →ₗ[K] B) (hL : ∀ y, q (L y) = y)
    (hker : ∀ x, q x = 0 → D x = a • x) :
    ∃ G : S →ₗ[K] B, ∀ x, (D-a • LinearMap.id : B →ₗ[K] B) x = G (q x) := by
  let D0 : B →ₗ[K] B := D-a • LinearMap.id
  refine ⟨D0.comp L,fun x => ?_⟩
  have hqv : q (x-L (q x)) = 0 := by simp [hL]
  have hz : D0 (x-L (q x)) = 0 := by simp [D0,hker _ hqv]
  change D0 x = D0 (L (q x))
  exact sub_eq_zero.mp (by simpa only [map_sub] using hz)

/-- Scalar action on the kernel permits an additive linear stage cost
even when different layers of the quotient tower have distinct shifts. -/
theorem exists_dirk_scalar_kernel_overhead :
    ∃ c : ℕ, 0 < c ∧ ∀ (q : B →ₐ[K] S) (D : B →ₗ[K] B) (E : S →ₗ[K] S)
      (a : K) (L : S →ₗ[K] B),
      (∀ y, q (L y) = y) →
      (∀ x, q (D x) = E (q x)) →
      (∀ x, q x = 0 → D x = a • x) →
      (∀ p s : ℕ, 0 < p → ∀ (A : Matrix (Fin s) (Fin s) K),
      (∀ i j, i < j → A i j = 0) →
      (∀ out : S →ₗ[K] K, ∃ b, ∀ t : FiniteRootedTree, t.order.val ≤ p →
        b ⬝ᵥ Φ t A = out (algebraWeight E t)) →
      ∃ A' : Matrix (Fin (s+c*p)) (Fin (s+c*p)) K,
        (∀ i j, i < j → A' i j = 0) ∧
        ∀ out : B →ₗ[K] K, ∃ b, ∀ t : FiniteRootedTree, t.order.val ≤ p →
          b ⬝ᵥ Φ t A' = out (algebraWeight D t)) := by
  obtain ⟨c,hc,h⟩ := exists_dirk_quotient_feedback (K:=K) (B:=B) (S:=S) 1
  refine ⟨c,hc,fun q D E a L hL hq hker p s hp A hA hout => ?_⟩
  obtain ⟨G,hG⟩ := shifted_kernel_factor q D a L hL hker
  exact h q D E a G 0 hq (fun x => by simpa using hG x) p s hp A hA hout
    ⟨fun n => if n = 0 then ⊤ else ⊥,by simp,by simp,fun n v hv => by simp⟩

end Perfect

/-- A fixed linear stage budget, uniform over all outputs of the algebra. -/
def LinearDIRKWidth {V : Type*} [CommRing V] [Algebra K V]
    (D : V →ₗ[K] V) : Prop :=
  ∃ c : ℕ, 0 < c ∧ ∀ p : ℕ, 0 < p →
    ∃ A : Matrix (Fin (c*p)) (Fin (c*p)) K,
      (∀ i j, i < j → A i j = 0) ∧
      ∀ out : V →ₗ[K] K, ∃ b, ∀ t : FiniteRootedTree, t.order.val ≤ p →
        b ⬝ᵥ Φ t A = out (algebraWeight D t)

theorem split_linear_dirk_width (d : ℕ) (hd : 0 < d)
    (D : (Fin d → K) →ₗ[K] (Fin d → K)) : LinearDIRKWidth D := by
  refine ⟨d,hd,fun p hp => ?_⟩
  obtain ⟨A,hA,hout⟩ := exists_erk_split_quotient d D p hp
  exact ⟨A,fun i j hij => hA i j hij.le,hout⟩

/-- Transfer the property along an algebra isomorphism intertwining the
extension operators, using the general naturality theorem for tree weights. -/
theorem linear_dirk_width_of_equiv (e : B ≃ₐ[K] S) (D : B →ₗ[K] B)
    (E : S →ₗ[K] S) (he : ∀ x, e (D x) = E (e x))
    (h : LinearDIRKWidth E) : LinearDIRKWidth D := by
  obtain ⟨c,hc,hout⟩ := h
  refine ⟨c,hc,fun p hp => ?_⟩
  obtain ⟨A,hA,hb⟩ := hout p hp
  refine ⟨A,hA,fun out => ?_⟩
  obtain ⟨b,hb'⟩ := hb (out.comp e.symm.toLinearMap)
  refine ⟨b,fun t ht => ?_⟩
  rw [hb' t ht,←AlgebraCover.map_algebraWeight e.toAlgHom D E he]
  simp

theorem split_linear_dirk_width_of_equiv (d : ℕ) (hd : 0 < d)
    (e : B ≃ₐ[K] (Fin d → K)) (D : B →ₗ[K] B) :
    LinearDIRKWidth D := by
  let E := e.toLinearMap.comp (D.comp e.symm.toLinearMap)
  exact linear_dirk_width_of_equiv e D E (fun x => by simp [E])
    (split_linear_dirk_width d hd E)


section Perfect
variable [Infinite K] [PerfectField K] [FiniteDimensional K B] [Nontrivial B]

/-- The linear-width property lifts along a surjective algebra quotient
on whose kernel the reference extension acts as a scalar. No algebraic
section is required. Iterating this theorem along a finite invariant
ideal flag proves linear DIRK width for the entire tower. -/
theorem linear_dirk_width_of_scalar_kernel (q : B →ₐ[K] S) (D : B →ₗ[K] B)
    (E : S →ₗ[K] S) (a : K) (hsurj : Function.Surjective q)
    (hq : ∀ x, q (D x) = E (q x)) (hker : ∀ x, q x = 0 → D x = a • x)
    (h : LinearDIRKWidth E) : LinearDIRKWidth D := by
  obtain ⟨L,hL⟩ := q.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj)
  have hL' (y : S) : q (L y) = y := congrArg (fun f : S →ₗ[K] S => f y) hL
  obtain ⟨c,hc,hc'⟩ := h
  obtain ⟨d,hd,hd'⟩ := exists_dirk_scalar_kernel_overhead (K:=K) (B:=B) (S:=S)
  refine ⟨c+d,by omega,fun p hp => ?_⟩
  obtain ⟨A,hA,hout⟩ := hc' p hp
  rw [Nat.add_mul]
  exact hd' q D E a L hL' hq hker p (c*p) hp A hA hout

end Perfect
end
end RKResearch.Certified.QuotientFeedback
