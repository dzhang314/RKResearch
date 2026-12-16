module

public import RKCert.ReviewedNative.PaidClockWeightSchedule
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Counts for younger-only clock charges in a moving cohort plan -/

namespace RKResearch.Certified.SDIRKReusableCohorts

/-- The second label of a charged pair is either born with the first,
or belongs to an older cohort still alive at the first label's birth.
The proof works for any finite inventory of real meetings, including
meetings that occur later than both births. -/
theorem younger_meeting_pair_card_le {σ : Type*} [DecidableEq σ]
    (pairs : Finset (σ × σ)) (birth : σ → ℕ) (life : ℕ → ℕ)
    (lifeMono : Monotone life) (newborn mark : ℕ → Finset σ)
    (seen : σ → ℕ → Prop)
    (firstSites : ∀ i, i ∈ newborn (birth i))
    (markedWidth : ∀ m, (mark m).card ≤ 2*life m+6)
    (earlier : ∀ u ∈ pairs, birth u.2 ≤ birth u.1)
    (actually : ∀ u ∈ pairs, ∃ t, seen u.1 t ∧ seen u.2 t)
    (availability : ∀ i t, seen i t → birth i ≤ t ∧
      (t=birth i ∨ i∈mark (birth i) ∧ t≤birth i+life (birth i)))
    (i : σ) :
    (pairs.filter fun u => u.1=i).card ≤
      (newborn (birth i)).card + life (birth i)*(2*life (birth i)+6) := by
  classical
  let n := birth i
  let L := life n
  let hit := pairs.filter fun u => u.1=i
  let window := Finset.Ico (n-L) n
  let oldpool := window.biUnion mark
  have inj : Set.InjOn (fun u : σ × σ => u.2) (hit : Set (σ × σ)) := by
    intro u hu v hv same
    have hu' : u ∈ hit := hu
    have hv' : v ∈ hit := hv
    exact Prod.ext ((Finset.mem_filter.mp hu').2.trans (Finset.mem_filter.mp hv').2.symm) same
  have part : hit.image Prod.snd ⊆ newborn n ∪ oldpool := by
    intro j hj
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hj
    have ⟨real,first⟩ := Finset.mem_filter.mp hu
    have le : birth u.2 ≤ n := by
      have h := earlier u real
      simpa only [first] using h
    by_cases ties : birth u.2=n
    · exact Finset.mem_union_left _ (ties ▸ firstSites u.2)
    · have older := lt_of_le_of_ne le ties
      obtain ⟨t,hit₀,hit₁⟩ := actually u real
      have tt : n≤t := by
        have hh := (availability u.1 t hit₀).1
        simpa only [first] using hh
      rcases (availability u.2 t hit₁).2 with now | ⟨marked,still⟩
      · omega
      · have less : life (birth u.2)≤L := lifeMono le
        have pos : n-L≤birth u.2 := by omega
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨birth u.2,Finset.mem_Ico.mpr ⟨pos,older⟩,marked⟩)
  have oldCount : oldpool.card ≤ L*(2*L+6) := by
    have wcount : window.card ≤ L := by
      change (Finset.Ico (n-L) n).card ≤ L
      rw [Nat.card_Ico]
      omega
    calc
      _ ≤ ∑ m ∈ window, (mark m).card := Finset.card_biUnion_le
      _ ≤ ∑ m ∈ window, (2*L+6) := by
        apply Finset.sum_le_sum
        intro m hm
        have lives : life m≤L := lifeMono (Finset.mem_Ico.mp hm).2.le
        exact (markedWidth m).trans (by omega)
      _ = window.card*(2*L+6) := by simp
      _ ≤ L*(2*L+6) := Nat.mul_le_mul_right _ wcount
  calc
    hit.card = (hit.image Prod.snd).card := (Finset.card_image_of_injOn inj).symm
    _ ≤ (newborn n ∪ oldpool).card := Finset.card_le_card part
    _ ≤ (newborn n).card + oldpool.card := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add_left oldCount _

private theorem five_mul_arithmetic {p n L : ℕ} (big : 199≤p) (year : n≤p/2)
    (depth : 2*(L*L)≤n) :
    L*(2*L+6)+(p+1)+p/2+2*p < 5*p := by
  have below : 6*L+1<p := by
    by_cases enough : 2≤L
    · have grow : 2*L≤L*L := Nat.mul_le_mul_right L enough
      omega
    · omega
  rw [show L*(2*L+6)=2*(L*L)+6*L by ring]
  omega

/-- Pay the exact younger-first load from actual meeting inventories,
marked lifetimes, total fixed-pin inventory, and at most two bank uses
per label. This gives the strict 5p comparison without a sqrt estimate.
The concrete moving schedule must still instantiate these hypotheses. -/
theorem cohort_clock_load_lt_five_mul {σ τ K : Type*} [DecidableEq σ] [Fintype τ]
    (p : ℕ) (big : 199≤p)
    (pairs : Finset (σ × σ)) (birth : σ → ℕ) (life : ℕ → ℕ)
    (lifeMono : Monotone life) (newborn mark : ℕ → Finset σ)
    (seen : σ → ℕ → Prop)
    (firstSites : ∀ i, i∈newborn (birth i))
    (newbornWidth : ∀ n, (newborn n).card ≤ p+1)
    (markedWidth : ∀ n, (mark n).card ≤ 2*life n+6)
    (year : ∀ i, birth i ≤ p/2)
    (depth : ∀ i, 2*(life (birth i)*life (birth i)) ≤ birth i)
    (earlier : ∀ u ∈ pairs, birth u.2≤birth u.1)
    (actually : ∀ u ∈ pairs, ∃ t, seen u.1 t ∧ seen u.2 t)
    (availability : ∀ i t, seen i t → birth i≤t ∧
      (t=birth i ∨ i∈mark (birth i) ∧ t≤birth i+life (birth i)))
    (pins : Finset (σ × K)) (allPins : Finset K) (pinWidth : allPins.card≤p/2)
    (pinInventory : ∀ u∈pins, u.2∈allPins)
    (bank : τ → Finset σ) (r : τ → ℕ) (bankWidth : ∀ t, (bank t).card+2*r t+1≤p)
    (uses : ∀ i, (Finset.univ.filter fun t => i∈bank t).card≤2)
    (i : σ) :
    (∑ t : τ, if i∈bank t then r t+1 else 0) +
      (pairs.filter fun u => u.1=i).card+(pins.filter fun u => u.1=i).card < 5*p := by
  classical
  have hPairs := younger_meeting_pair_card_le pairs birth life lifeMono newborn mark seen
    firstSites markedWidth earlier actually availability i
  let pinnedHere := pins.filter fun u => u.1=i
  have pinMap : Set.InjOn (fun u : σ × K => u.2) (pinnedHere : Set (σ × K)) := by
    intro u hu v hv eq
    have hu' : u ∈ pinnedHere := hu
    have hv' : v ∈ pinnedHere := hv
    exact Prod.ext ((Finset.mem_filter.mp hu').2.trans (Finset.mem_filter.mp hv').2.symm) eq
  have pinUse : pinnedHere.card≤p/2 := by
    have sub : pinnedHere.image Prod.snd ⊆ allPins := by
      intro v hv
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
      exact pinInventory u (Finset.mem_filter.mp hu).1
    rw [← Finset.card_image_of_injOn pinMap]
    exact (Finset.card_le_card sub).trans pinWidth
  let takes := Finset.univ.filter fun t => i∈bank t
  have mixed : (∑ t : τ, if i∈bank t then r t+1 else 0) ≤ 2*p := by
    rw [← Finset.sum_filter]
    calc
      _ ≤ ∑ t ∈ takes, p := by
        apply Finset.sum_le_sum
        intro t _
        have h := bankWidth t
        omega
      _ = takes.card*p := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (uses i)
  have ar := five_mul_arithmetic big (year i) (depth i)
  have bw := newbornWidth (birth i)
  dsimp only [pinnedHere] at pinUse
  omega

open PaidClockWeightSchedule ParametricNodalMoments

/-- The actual scalar clock/weight schedule on the full coefficient
field at the strict 5p cutoff. The combinatorial hypotheses describe
the physical meetings, expiry, bank uses and placements, not a
precomputed polynomial clock-load inequality. -/
theorem exists_paid_clock_weight_schedule_above_five_mul
    {σ τ Lift K : Type*} [LinearOrder σ] [WellFoundedGT σ] [Finite σ]
    [Fintype τ] [Field K] [Fintype K]
    (p : ℕ) (big : 199≤p) (wide : 5*p<Fintype.card K) (paid : (p.factorial : K) ≠ 0)
    (pairs : Finset (σ × σ)) (orientation : ∀ u∈pairs, u.1<u.2)
    (birth : σ → ℕ) (life : ℕ → ℕ) (lifeMono : Monotone life)
    (newborn mark : ℕ → Finset σ) (seen : σ → ℕ → Prop)
    (firstSites : ∀ i, i∈newborn (birth i))
    (newbornWidth : ∀ n, (newborn n).card ≤ p+1)
    (markedWidth : ∀ n, (mark n).card ≤ 2*life n+6)
    (year : ∀ i, birth i ≤ p/2)
    (depth : ∀ i, 2*(life (birth i)*life (birth i)) ≤ birth i)
    (earlier : ∀ u ∈ pairs, birth u.2≤birth u.1)
    (actually : ∀ u ∈ pairs, ∃ t, seen u.1 t ∧ seen u.2 t)
    (availability : ∀ i t, seen i t → birth i≤t ∧
      (t=birth i ∨ i∈mark (birth i) ∧ t≤birth i+life (birth i)))
    (pins : Finset (σ × K)) (allPins : Finset K) (pinWidth : allPins.card≤p/2)
    (pinInventory : ∀ u∈pins, u.2∈allPins)
    (bank : τ → Finset σ) (r : τ → ℕ) (bankWidth : ∀ t, (bank t).card+2*r t+1≤p)
    (uses : ∀ i, (Finset.univ.filter fun t => i∈bank t).card≤2)
    (order : Lift → ℕ) (targetCap : ∀ t, order t≤p)
    (placed : (t : Lift) → Fin (order t+1) → σ ⊕ K)
    (distinct : ∀ t, Function.Injective (placed t))
    (pairCovered : ∀ (t : Lift) (i j : Fin (order t+1)) (u v : σ),
      placed t i = Sum.inl u → placed t j = Sum.inl v → u<v → (u,v)∈pairs)
    (pinCovered : ∀ (t : Lift) (i j : Fin (order t+1)) (u : σ) (a : K),
      placed t i = Sum.inl u → placed t j = Sum.inr a → (u,a)∈pins) :
    ∃ x : σ → K, (∀ t, MvPolynomial.eval x (sampleGramGate (bank t) (r t)) ≠ 0) ∧
      ∃ w : (t : Lift) → Fin (order t+1) → K,
        ∀ t, let c := Sum.elim x id ∘ placed t
          Function.Injective c ∧ (∀ i, w t i ≠ 0) ∧
          (∀ j<order t, ∑ i, w t i*c i^j = 1/((j+1 : ℕ) : K)) ∧
          (∑ i, w t i*c i^(order t)) ≠ 1/((order t+1 : ℕ) : K) := by
  have clockPay (i : σ) :
      (∑ t : τ, if i∈bank t then r t+1 else 0) +
        (pairs.filter fun u => u.1=i).card+(pins.filter fun u => u.1=i).card <
          (Finset.univ : Finset K).card := by
    rw [Finset.card_univ]
    exact (cohort_clock_load_lt_five_mul p big pairs birth life lifeMono newborn mark seen
      firstSites newbornWidth markedWidth year depth earlier actually availability pins
      allPins pinWidth pinInventory bank r bankWidth uses i).trans wide
  have weightPay (t : Lift) : order t+2<(Finset.univ : Finset K).card := by
    rw [Finset.card_univ]
    have h := targetCap t
    omega
  obtain ⟨x,_,banks,w,receipts⟩ := exists_paid_clock_weight_schedule bank r bankWidth paid
    pairs orientation pins (fun _ => Finset.univ) clockPay order placed distinct
    pairCovered pinCovered (fun _ => Finset.univ) weightPay
  exact ⟨x,banks,w,receipts⟩

end RKResearch.Certified.SDIRKReusableCohorts
