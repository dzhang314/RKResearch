module

public import RKCert.ReviewedNative.UnitSpine
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Nakayama

@[expose] public section

/-! Left-weight tail generators suffice for unit-subdiagonal ERK comparison.
The selector is computed in the original ring, not in the proof's quotient. -/

namespace RKResearch.Certified.UnitSpine

open scoped Matrix

variable {R : Type*} [CommRing R] {n : ℕ} {A B : Matrix (Fin n) (Fin n) R}
  {b c : Fin n → R}

/-- The tail beginning at index k; the empty tail generates the zero ideal. -/
def tailIdeal (b : Fin n → R) (k : ℕ) : Ideal R :=
  Ideal.span (b '' {u | k ≤ u.val})

/-- Scan the h-tail backwards, retaining a generator precisely when it
extends the later span modulo I times the entire h-tail. -/
def TailPaid (I : Ideal R) (b : Fin n → R) (t h : Fin n) : Prop :=
  b t ∉ tailIdeal b (t.val+1) ⊔ I * tailIdeal b h.val

private theorem omitted_mul {I J : Ideal R} {x : R} {t h : Fin n}
    (omitted : ¬ TailPaid I b t h)
    (later : ∀ u, t < u → b u * x ∈ I * J)
    (whole : ∀ u, h ≤ u → b u * x ∈ J) : b t * x ∈ I * J := by
  have extend {k : ℕ} {K : Ideal R} (ok : ∀ u : Fin n, k ≤ u.val → b u * x ∈ K) :
      tailIdeal b k ≤ K.colon {x} := by
    apply Ideal.span_le.mpr
    rintro _ ⟨u, hu, rfl⟩
    exact Submodule.mem_colon_singleton.mpr (ok u hu)
  have bound : tailIdeal b (t.val+1) ⊔ I * tailIdeal b h.val ≤ (I * J).colon {x} := by
    refine sup_le (extend (k := t.val+1) later) (Ideal.mul_le.mpr ?_)
    intro r hr s hs
    rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_assoc]
    exact Ideal.mul_mem_mul hr (Submodule.mem_colon_singleton.mp (extend (k := h.val) whole hs))
  exact Submodule.mem_colon_singleton.mp (bound (Classical.not_not.mp omitted))

theorem Spine.map {S : Type*} [CommRing S] (a : Spine A) (f : R →+* S) : Spine (A.map f) :=
  ⟨fun i j ij => by rw [Matrix.map_apply, a.strict i j ij, map_zero],
    fun i j ij => (a.edge i j ij).map f⟩

/-- Comparison using tail generators modulo any ideal in the Jacobson radical.
No Noetherian hypothesis: only finitely many weighted tall defects are used. -/
theorem weighted_prefixes_tail (a : Spine A) (d : Spine B) {I : Ideal R}
    (small : I ≤ Ideal.jacobson ⊥)
    (talls : ∀ t : Fin n, b ⬝ᵥ Φ (tall t.val) A = c ⬝ᵥ Φ (tall t.val) B)
    (forks : ∀ t : Fin n, ∀ h ≤ t, TailPaid I b t h → ∀ i : ℕ, 0 < i → i ≤ h.val →
      b ⬝ᵥ Φ (fork i h.val (t.val-h.val)) A = c ⬝ᵥ Φ (fork i h.val (t.val-h.val)) B) :
    ∀ t, b t = c t ∧ ∀ k ≤ t, ∀ j, b t * A k j = b t * B k j := by
  let D : Fin n × Fin n × Fin n → R := fun p =>
    b p.1 * (Φ (tall p.2.2.val) A p.2.1 - Φ (tall p.2.2.val) B p.2.1)
  let J := Ideal.span (D '' {p | p.2.1 ≤ p.1})
  let q := Ideal.Quotient.mk (I * J)
  have test (T : FiniteRootedTree) (eq : b ⬝ᵥ Φ T A = c ⬝ᵥ Φ T B) :
      (q ∘ b) ⬝ᵥ Φ T (A.map q) = (q ∘ c) ⬝ᵥ Φ T (B.map q) := by
    simpa only [RingHom.map_dotProduct, map_Φ] using congrArg q eq
  have col (t h : Fin n) (i : ℕ) :
      b t * (Φ (tall i) A h - Φ (tall i) B h) ∈ I * J ↔
      (q ∘ b) t * (Φ (tall i) (A.map q) h - Φ (tall i) (B.map q) h) = 0 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_sub, ← map_Φ, ← map_Φ]
    rfl
  have pairs : ∀ t, (q ∘ b) t = (q ∘ c) t ∧
      ∀ k ≤ t, ∀ j, (q ∘ b) t * A.map q k j = (q ∘ b) t * B.map q k j := by
    refine weighted_prefixes_of (a.map q) (d.map q) (TailPaid I b)
      (fun t => test _ (talls t)) (fun t h ht p i zi ih => test _ (forks t h ht p i zi ih)) ?_
    intro t h _ omitted i _ ih later
    apply (col t h i).mp
    refine omitted_mul omitted (fun u tu => (col u h i).mpr (later u tu)) ?_
    intro u hu
    exact Ideal.subset_span ⟨(u, h, ⟨i, lt_of_le_of_lt ih h.isLt⟩), hu, rfl⟩
  have bound : J ≤ I * J := by
    apply Ideal.span_le.mpr
    rintro _ ⟨⟨t, h, i⟩, ht, rfl⟩
    apply (col t h i.val).mpr
    rw [mul_sub, sub_eq_zero]
    exact weighted_Φ (a.map q).strict (d.map q).strict (pairs t).2 _ h ht
  have fg : J.FG := Submodule.fg_span ((Set.toFinite _).image D)
  have zero : J = ⊥ := (Submodule.eq_smul_of_le_smul_of_le_jacobson
    (I := I) fg bound small).trans (Ideal.bot_mul J)
  have inj : Function.Injective q := by
    intro x y eq
    have mem : x - y ∈ I * J := Ideal.Quotient.eq.mp eq
    rwa [zero, Ideal.mul_bot, Ideal.mem_bot, sub_eq_zero] at mem
  intro t
  refine ⟨inj (pairs t).1, ?_⟩
  intro k kt j
  apply inj
  rw [map_mul, map_mul]
  exact (pairs t).2 k kt j

/-- Local-ring tail-generator test, including unequal widths. -/
theorem all_trees_local [IsLocalRing R] {m : ℕ} {M : Matrix (Fin m) (Fin m) R} {w : Fin m → R}
    (nm : n ≤ m) (a : Spine M) (d : Spine B)
    (talls : ∀ t : Fin m, w ⬝ᵥ Φ (tall t.val) M = c ⬝ᵥ Φ (tall t.val) B)
    (forks : ∀ t : Fin n, ∀ h ≤ t, TailPaid (IsLocalRing.maximalIdeal R) (w ∘ Fin.castLE nm) t h →
      ∀ i : ℕ, 0 < i → i ≤ h.val → w ⬝ᵥ Φ (fork i h.val (t.val-h.val)) M =
        c ⬝ᵥ Φ (fork i h.val (t.val-h.val)) B) :
    ∀ T, w ⬝ᵥ Φ T M = c ⬝ᵥ Φ T B := by
  apply all_trees_of nm a d talls
  intro A ap pre
  exact weighted_prefixes_tail ap d (b := w ∘ Fin.castLE nm) (c := c)
    (IsLocalRing.maximalIdeal_le_jacobson ⊥)
    (fun t => (pre _).trans (talls (Fin.castLE nm t)))
    (fun t h ht p i zi ih => (pre _).trans (forks t h ht p i zi ih))

end RKResearch.Certified.UnitSpine
