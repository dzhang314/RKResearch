module

public import RKCert.ReviewedNative.Chronological.Compression

@[expose] public section

/-! # A shared defect space on the square chronological band

Divided powers are supplied as columns and never
encoded as Polynomial. Output weights may vanish (e.g. for reverse clocks).
The exact same W absorbs both operator residuals. No induced action on a
quotient by U is asserted.
-/
namespace RKResearch.Certified.Graded.Chronological

open Module
open scoped BigOperators

noncomputable section

variable {K : Type*} [Field K] {s d : ℕ}

/-- The square normalized band used by both rank estimates. The choice of
origin or of strict versus weak compression is not part of this data. -/
structure ResidualBand (K : Type*) [Field K] (d budget : ℕ) where
  h : Fin (d + 1) → Fin (d + 1) → K
  x : Fin (d + 1) → K
  B : Fin (d + 1) → Fin (d + 1) → K
  W : Submodule K (Fin (d + 1) → K)
  rank : finrank K W ≤ budget
  independent : LinearIndependent K h
  clockDefect : ∀ k : Fin d,
    (fun i => ((k.val + 1 : ℕ) : K) * h i k.succ - x i * h i k.castSucc) ∈ W
  primDefect : ∀ k : Fin d,
    (fun i => h i k.succ - ∑ j, B i j * h j k.castSucc) ∈ W

structure CompressedBand (K : Type*) [Field K] (d budget : ℕ) where
  h : Fin (d + 1) → Fin (d + 1) → K
  x : Fin (d + 1) → K
  B : Fin (d + 1) → Fin (d + 1) → K
  W : Submodule K (Fin (d + 1) → K)
  rank : finrank K W ≤ budget
  first : ∀ k, h 0 k = if k = 0 then 1 else 0
  independent : LinearIndependent K h
  strict : ∀ i j, i ≤ j → B i j = 0
  clockDefect : ∀ k : Fin d,
    (fun i => ((k.val + 1 : ℕ) : K) * h i k.succ - x i * h i k.castSucc) ∈ W
  primDefect : ∀ k : Fin d,
    (fun i => h i k.succ - ∑ j, B i j * h j k.castSucc) ∈ W

/-- Forget the two strict seven-jet requirements, not any of the residuals. -/
def CompressedBand.toResidualBand {g : ℕ} (P : CompressedBand K d g) :
    ResidualBand K d g :=
  ⟨P.h, P.x, P.B, P.W, P.rank, P.independent, P.clockDefect, P.primDefect⟩

private theorem normalized_columns_injective
    (U : Submodule K (Stages K (s + 1))) (E : Fin (d + 1) → Stages K (s + 1))
    (sep : ∀ a, Fintype.linearCombination K E a ∈ U → a = 0) :
    Function.Injective (Fintype.linearCombination K (fun k => normalize U (E k))) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  apply sep a
  rw [← normalize_ker U, LinearMap.mem_ker]
  simpa only [Fintype.linearCombination_apply, map_sum, map_smul] using ha

/-- If T takes U into V, changing the input by its lift changes the output
only in V. This transports residuals without assuming that T preserves U. -/
theorem normalize_transport {U V : Submodule K (Stages K s)} {T : Stages K s →ₗ[K] Stages K s}
    (closed : U ≤ V.comap T) {v w : Stages K s} (h : w - T v ∈ V) :
    normalize U w - normalize U (T (normalize U v)) ∈ V.map (normalize U) := by
  have hw : T v - T (normalize U v) ∈ V := by
    rw [← map_sub]
    exact closed (sub_normalize_mem U v)
  rw [← map_sub]
  exact Submodule.mem_map_of_mem (by simpa only [sub_add_sub_cancel] using V.add_mem h hw)

/-- Two maps from adjacent rank-one filtration steps share a source:
if both take U into V and V into W, a map nonzero modulo V on V
determines the other up to a single scalar modulo V. -/
theorem exists_proportional_mod_of_line_steps
    {E : Type*} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    {U V W : Submodule K E} {T Z : E →ₗ[K] E}
    (hUV : U ≤ V) (hVW : V ≤ W)
    (dimUV : finrank K V ≤ finrank K U + 1) (dimVW : finrank K W ≤ finrank K V + 1)
    (hTU : U ≤ V.comap T) (hZU : U ≤ V.comap Z)
    (hTV : V ≤ W.comap T) (hZV : V ≤ W.comap Z)
    {w : E} (hw : w ∈ V) (hZw : Z w ∉ V) :
    ∃ μ : K, V ≤ V.comap (T - μ • Z) := by
  have line {L M : Submodule K E} (inc : L ≤ M) (cap : finrank K M ≤ finrank K L + 1)
      {x : E} (mem : x ∈ M) (out : x ∉ L) : M = L ⊔ K ∙ x :=
    (Submodule.eq_of_le_of_finrank_le
      (sup_le inc ((Submodule.span_singleton_le_iff_mem _ _).mpr mem))
      (cap.trans_eq (Submodule.finrank_sup_span_singleton out).symm)).symm
  have out : w ∉ U := fun mem => hZw (hZU mem)
  have hT : T w ∈ V ⊔ K ∙ Z w := line hVW dimVW (hZV hw) hZw ▸ hTV hw
  obtain ⟨v, hv, z, hz, eq⟩ := Submodule.mem_sup.mp hT
  obtain ⟨μ, rfl⟩ := Submodule.mem_span_singleton.mp hz
  refine ⟨μ, (line hUV dimUV hw out).le.trans ?_⟩
  refine sup_le (fun x hx => ?_) ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
  · exact V.sub_mem (hTU hx) (V.smul_mem μ (hZU hx))
  · change T w - μ • Z w ∈ V
    rw [← eq, add_sub_cancel_right]
    exact hv

/-- Once the retained rows and their primitive action are known, both
normalized defects are paid by the same restricted image of V. -/
private def residualBandOnRows
    (U V : Submodule K (Stages K (s + 1))) (inc : U ≤ V)
    (T : Stages K (s + 1) →ₗ[K] Stages K (s + 1))
    (x : Stages K (s + 1)) (E : Fin (d + 1) → Stages K (s + 1))
    (label : Fin (d + 1) → Fin (s + 1)) (B : Fin (d + 1) → Fin (d + 1) → K)
    (independent : LinearIndependent K (fun i k => normalize U (E k) (label i)))
    (causal : ∀ i k, normalize U (T (normalize U (E k))) (label i) =
      ∑ j, B i j * normalize U (E k) (label j))
    (closedT : U ≤ V.comap T) (closedC : U ≤ V.comap (LinearMap.mulLeft K x))
    (clock : ∀ k : Fin d, ((k.val + 1 : ℕ) : K) • E k.succ =
      LinearMap.mulLeft K x (E k.castSucc))
    (prim : ∀ k : Fin d, E k.succ - T (E k.castSucc) ∈ V) :
    ResidualBand K d (finrank K V - finrank K U) := by
  classical
  let N := normalize U
  let E' (k : Fin (d + 1)) := N (E k)
  let S := N.comp T
  let restrict : Stages K (s + 1) →ₗ[K] (Fin (d + 1) → K) :=
    LinearMap.pi fun i => LinearMap.proj (label i)
  let W₀ := V.map N
  let W := W₀.map restrict
  have rank : finrank K W ≤ finrank K V - finrank K U := by
    have le : finrank K W ≤ finrank K W₀ := Submodule.finrank_map_le _ _
    have eq : finrank K W₀ + finrank K U = finrank K V := finrank_map_normalize_add inc
    omega
  refine ⟨fun i k => E' k (label i), fun i => x (label i), B, W, rank,
    independent, ?_, ?_⟩
  · intro k
    have h := normalize_transport closedC (v := E k.castSucc) (w := ((k.val + 1 : ℕ) : K) • E k.succ)
      (by rw [clock k, sub_self]; exact V.zero_mem)
    rw [map_smul, normalize_on_diag] at h
    exact Submodule.mem_map_of_mem (f := restrict) h
  · intro k
    have hz : restrict (E' k.succ - S (E' k.castSucc)) ∈ W :=
      Submodule.mem_map_of_mem (normalize_transport closedT (prim k))
    convert hz using 1
    funext i
    change E' k.succ (label i) - (∑ j, B i j * E' k.castSucc (label j)) =
      (E' k.succ - S (E' k.castSucc)) (label i)
    have row := causal i k.castSucc
    change S (E' k.castSucc) (label i) = ∑ j, B i j * E' k.castSucc (label j) at row
    rw [Pi.sub_apply, row]

/-- The final monomial seed, not an extra independent column. -/
def ResidualBand.TopPaid {g : ℕ} (P : ResidualBand K d g) : Prop :=
  (fun i => ((d+1 : ℕ) : K) * (∑ j, P.B i j * P.h j (Fin.last d)) -
    P.x i * P.h i (Fin.last d)) ∈ P.W

/-- One witness for weak and strict chronology. Anchoring and payment of
the final primitive/clock combination are independent extra conclusions. -/
theorem causal_residualBand_exists
    (U V : Submodule K (Stages K (s + 1))) (inc : U ≤ V)
    (T : Stages K (s + 1) →ₗ[K] Stages K (s + 1)) (weak : WeakCausal T)
    (x : Stages K (s + 1)) (E : Fin (d + 1) → Stages K (s + 1))
    (sep : ∀ a, Fintype.linearCombination K E a ∈ U → a = 0)
    (closedT : U ≤ V.comap T) (closedC : U ≤ V.comap (LinearMap.mulLeft K x))
    (clock : ∀ k : Fin d, ((k.val + 1 : ℕ) : K) • E k.succ =
      LinearMap.mulLeft K x (E k.castSucc))
    (prim : ∀ k : Fin d, E k.succ - T (E k.castSucc) ∈ V) :
    ∃ P : ResidualBand K d (finrank K V - finrank K U),
      (∀ i j, i < j → P.B i j = 0) ∧
      (StrictCausal T → ∀ i j, i ≤ j → P.B i j = 0) ∧
      ((∀ u ∈ U, u 0 = 0) → E 0 0 ≠ 0 →
        (∀ k, P.h 0 k = E k 0) ∧ ((∀ v ∈ V, v 0 = 0) → ∀ w ∈ P.W, w 0 = 0)) ∧
      (((d+1 : ℕ) : K) • T (E (Fin.last d)) - LinearMap.mulLeft K x (E (Fin.last d)) ∈ V →
        P.TopPaid) := by
  classical
  let E' (k : Fin (d + 1)) := normalize U (E k)
  let S := (normalize U).comp T
  obtain ⟨L⟩ := weakRowCompression_exists E' S (normalize_comp_weak U weak)
    (normalized_columns_injective U E sep)
  let P := residualBandOnRows U V inc T x E L.label L.B L.independent L.causal
    closedT closedC clock prim
  refine ⟨P, L.weak, fun h => L.strict_of_strict (normalize_comp_strict U h), ?_, ?_⟩
  · intro origin nz
    have first := L.first_of_anchor (by
      change normalize U (E 0) 0 ≠ 0
      rwa [normalize_anchor U origin])
    constructor
    · intro k
      change normalize U (E k) (L.label 0) = E k 0
      rw [first, normalize_anchor U origin]
    · intro vanish
      rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      change normalize U v (L.label 0) = 0
      rw [first, normalize_anchor U origin, vanish v hv]
  · intro seed
    let n : K := ((d+1 : ℕ) : K)
    let v := E (Fin.last d)
    let C := LinearMap.mulLeft K x
    have closed : U ≤ V.comap (C - n • T) :=
      fun _ hu => V.sub_mem (closedC hu) (V.smul_mem n (closedT hu))
    have norm := normalize_transport closed (v := v) (w := 0)
      (by rw [zero_sub, LinearMap.sub_apply, neg_sub]; exact seed)
    rw [map_zero, zero_sub, ← map_neg, LinearMap.sub_apply, neg_sub, LinearMap.smul_apply,
      map_sub, map_smul, normalize_on_diag U x] at norm
    let R : Stages K (s+1) →ₗ[K] Stages K (d+1) :=
      LinearMap.pi fun i => LinearMap.proj (L.label i)
    have paid : R (n • S (E' (Fin.last d)) - C (E' (Fin.last d))) ∈ P.W :=
      Submodule.mem_map_of_mem norm
    unfold ResidualBand.TopPaid
    convert paid using 1
    funext i
    change n * (∑ j, L.B i j * E' (Fin.last d) (L.label j)) -
        x (L.label i) * E' (Fin.last d) (L.label i) =
      n * S (E' (Fin.last d)) (L.label i) - x (L.label i) * E' (Fin.last d) (L.label i)
    rw [L.causal i (Fin.last d)]

theorem compressedBand_exists
    (U V : Submodule K (Stages K (s + 1))) (inc : U ≤ V)
    (origin : ∀ u ∈ U, u 0 = 0)
    (T : Stages K (s + 1) →ₗ[K] Stages K (s + 1)) (strict : StrictCausal T)
    (x : Stages K (s + 1)) (E : Fin (d + 1) → Stages K (s + 1))
    (anchor : ∀ k, E k 0 = if k = 0 then 1 else 0)
    (sep : ∀ a, Fintype.linearCombination K E a ∈ U → a = 0)
    (closedT : U ≤ V.comap T) (closedC : U ≤ V.comap (LinearMap.mulLeft K x))
    (clock : ∀ k : Fin d, ((k.val + 1 : ℕ) : K) • E k.succ =
      LinearMap.mulLeft K x (E k.castSucc))
    (prim : ∀ k : Fin d, E k.succ - T (E k.castSucc) ∈ V) :
    Nonempty (CompressedBand K d (finrank K V - finrank K U)) := by
  have weak : WeakCausal T := fun i v h => strict i v (fun j hj => h j hj.le)
  obtain ⟨P, _, lower, first, _⟩ := causal_residualBand_exists U V inc T weak x E sep
    closedT closedC clock prim
  have nz : E 0 0 ≠ 0 := by simp [anchor]
  exact ⟨⟨P.h, P.x, P.B, P.W, P.rank, fun k => ((first origin nz).1 k).trans (anchor k),
    P.independent, lower strict, P.clockDefect, P.primDefect⟩⟩

/-- For a weakly causal primitive no physical origin is assumed. -/
theorem weak_residualBand_exists
    (U V : Submodule K (Stages K (s + 1))) (inc : U ≤ V)
    (T : Stages K (s + 1) →ₗ[K] Stages K (s + 1)) (weak : WeakCausal T)
    (x : Stages K (s + 1)) (E : Fin (d + 1) → Stages K (s + 1))
    (sep : ∀ a, Fintype.linearCombination K E a ∈ U → a = 0)
    (closedT : U ≤ V.comap T) (closedC : U ≤ V.comap (LinearMap.mulLeft K x))
    (clock : ∀ k : Fin d, ((k.val + 1 : ℕ) : K) • E k.succ =
      LinearMap.mulLeft K x (E k.castSucc))
    (prim : ∀ k : Fin d, E k.succ - T (E k.castSucc) ∈ V) :
    ∃ P : ResidualBand K d (finrank K V - finrank K U),
      ∀ i j, i < j → P.B i j = 0 := by
  obtain ⟨P, lower, _⟩ := causal_residualBand_exists U V inc T weak x E sep
    closedT closedC clock prim
  exact ⟨P, lower⟩

theorem line_of_finrank_le_one {W : Submodule K (Stages K s)} (cap : finrank K W ≤ 1) :
    ∃ u : Stages K s, ∀ w ∈ W, ∃ a : K, w = a • u := by
  classical
  by_cases h : ∃ u ∈ W, u ≠ 0
  · obtain ⟨u, hu, un⟩ := h
    have eq : (K ∙ u : Submodule K (Stages K s)) = W :=
      Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem ..).mpr hu)
        (by rwa [finrank_span_singleton un])
    refine ⟨u, fun w hw => ?_⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (eq.symm ▸ hw)
    exact ⟨a, ha.symm⟩
  · refine ⟨0, fun w hw => ⟨0, ?_⟩⟩
    have z : w = 0 := by
      by_contra wn
      exact h ⟨w, hw, wn⟩
    simp [z]

/-- The finite rank-one interface uses a single column u for both errors. -/
structure RawSevenJets (K : Type*) [Field K] where
  h : Fin 7 → Fin 7 → K
  x : Fin 7 → K
  u : Fin 7 → K
  B : Fin 7 → Fin 7 → K
  r : Fin 6 → K
  t : Fin 6 → K
  first : ∀ k, h 0 k = if k = 0 then 1 else 0
  independent : LinearIndependent K h
  strict : ∀ i j, i ≤ j → B i j = 0
  clock : ∀ (i : Fin 7) (k : Fin 6),
    ((k.val + 1 : ℕ) : K) * h i k.succ = x i * h i k.castSucc + u i * r k
  primitive : ∀ (i : Fin 7) (k : Fin 6),
    h i k.succ = (∑ j, B i j * h j k.castSucc) + u i * t k

theorem CompressedBand.exists_raw (P : CompressedBand K 6 1) : Nonempty (RawSevenJets K) := by
  classical
  obtain ⟨u, line⟩ := line_of_finrank_le_one P.rank
  choose r hr using fun k => line _ (P.clockDefect k)
  choose t ht using fun k => line _ (P.primDefect k)
  refine ⟨⟨P.h, P.x, u, P.B, r, t, P.first, P.independent, P.strict, ?_, ?_⟩⟩
  · intro i k
    have e := congrFun (hr k) i
    simpa only [Pi.smul_apply, smul_eq_mul, mul_comm (r k), add_comm] using eq_add_of_sub_eq e
  · intro i k
    have e := congrFun (ht k) i
    simpa only [Pi.smul_apply, smul_eq_mul, mul_comm (t k), add_comm] using eq_add_of_sub_eq e

end
end RKResearch.Certified.Graded.Chronological
