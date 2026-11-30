module

public import Init

/-! Literal reverse-bank deletion, rerouting and chronology.
Zero is the true terminal, not its numerical clock class. A strict row
at i may only read donors j<i. Parallel taps preserve the order of the
original finite sum and do not require field assumptions. -/

@[expose] public section
namespace RKCert.ReviewedNative.ERK10RankZeroReverseBank

def firstBelow (p : Nat → Bool) : Nat → Option Nat
  | 0 => none
  | n+1 =>
    match firstBelow p n with
    | some j => some j
    | none => if p n then some n else none

theorem firstBelow_spec (p : Nat → Bool) (n : Nat) :
    (firstBelow p n = none ↔ ∀ k < n, p k = false) ∧
    (∀ j, firstBelow p n = some j ↔
      j < n ∧ p j = true ∧ ∀ k < j, p k = false) := by
  induction n with
  | zero => simp [firstBelow]
  | succ n ih =>
    cases h : firstBelow p n with
    | none =>
      have old := ih.1.mp h
      cases hp : p n with
      | false =>
        constructor
        · constructor
          · intro _ k hk
            by_cases hkn : k = n
            · simpa [hkn] using hp
            · exact old k (by omega)
          · intro _
            simp [firstBelow, h, hp]
        · intro j
          constructor
          · simp [firstBelow, h, hp]
          · intro ⟨hj, hpj, _⟩
            have he : p j = false := by
              by_cases hjn : j = n
              · simpa [hjn] using hp
              · exact old j (by omega)
            simp [he] at hpj
      | true =>
        constructor
        · constructor
          · simp [firstBelow, h, hp]
          · intro hh
            have := hh n (Nat.lt_succ_self n)
            simp [hp] at this
        · intro j
          simp only [firstBelow, h, hp, ite_true, Option.some.injEq]
          constructor
          · intro hj
            subst j
            exact ⟨Nat.lt_succ_self n, hp, old⟩
          · intro ⟨hj, hpj, _⟩
            by_cases hjn : j = n
            · exact hjn.symm
            · have he := old j (by omega)
              simp [he] at hpj
    | some i =>
      obtain ⟨hi, hpi, prior⟩ := (ih.2 i).mp h
      constructor
      · constructor
        · simp [firstBelow, h]
        · intro hh
          have := hh i (by omega)
          simp [hpi] at this
      · intro j
        simp only [firstBelow, h, Option.some.injEq]
        constructor
        · intro hji
          subst j
          exact ⟨by omega, hpi, prior⟩
        · intro ⟨_, hpj, hpast⟩
          by_cases hij : i = j
          · exact hij
          · by_cases hlt : i < j
            · have hv := hpast i hlt
              simp [hpi] at hv
            · have hv := prior j (by omega)
              simp [hpj] at hv

structure Sites (C : Type) where
  clock : Nat → C
  live : Nat → Bool
  active : Nat → Bool

namespace Sites
variable {C : Type} [DecidableEq C]

/-- Compare active ghosts only, not live peers of the same clock. -/
def ghostAt (s : Sites C) (i j : Nat) : Bool :=
  !s.live j && s.active j && decide (s.clock j = s.clock i)

theorem ghostAt_spec (s : Sites C) (i j : Nat) :
    s.ghostAt i j = true ↔
      s.live j = false ∧ s.active j = true ∧ s.clock j = s.clock i := by
  simp [ghostAt, Bool.and_eq_true, and_assoc]

/-- First active ghost in reverse order, except all lives are kept and
every truly dormant ghost is removed. -/
def rep (s : Sites C) (i : Nat) : Option Nat :=
  if s.live i then some i
  else if s.active i then firstBelow (s.ghostAt i) (i+1)
  else none

theorem rep_live (s : Sites C) {i : Nat} (hl : s.live i = true) :
    s.rep i = some i := by simp [rep, hl]

theorem rep_none_iff (s : Sites C) (i : Nat) :
    s.rep i = none ↔ s.live i = false ∧ s.active i = false := by
  cases hl : s.live i <;> cases ha : s.active i <;> simp [rep, hl, ha]
  intro hn
  have old := ((firstBelow_spec (s.ghostAt i) (i+1)).1.mp hn) i (by omega)
  have now : s.ghostAt i i = true := (ghostAt_spec s i i).2 ⟨hl, ha, rfl⟩
  simp [now] at old

theorem rep_activeGhost (s : Sites C) {i j : Nat}
    (hl : s.live i = false) (ha : s.active i = true)
    (hr : s.rep i = some j) :
    j ≤ i ∧ s.live j = false ∧ s.active j = true ∧
      s.clock j = s.clock i ∧
      ∀ k < j, s.ghostAt i k = false := by
  have hr' : firstBelow (s.ghostAt i) (i+1) = some j := by simpa [rep, hl, ha] using hr
  obtain ⟨hj, hg, hpast⟩ := ((firstBelow_spec (s.ghostAt i) (i+1)).2 j).mp hr'
  obtain ⟨hjl, hja, hjc⟩ := (ghostAt_spec s i j).mp hg
  exact ⟨by omega, hjl, hja, hjc, hpast⟩

theorem rep_lt_or_eq (s : Sites C) {i j : Nat} (hr : s.rep i = some j) : j ≤ i := by
  cases hl : s.live i with
  | true =>
    have h := Option.some.inj ((s.rep_live hl).symm.trans hr)
    omega
  | false =>
    cases ha : s.active i with
    | false =>
      have hn := (s.rep_none_iff i).2 ⟨hl, ha⟩
      simp [hn] at hr
    | true => exact (s.rep_activeGhost hl ha hr).1

theorem rep_idempotent (s : Sites C) {i j : Nat} (hr : s.rep i = some j) :
    s.rep j = some j := by
  cases hl : s.live i with
  | true =>
    have h := Option.some.inj ((s.rep_live hl).symm.trans hr)
    simpa [← h] using s.rep_live hl
  | false =>
    cases ha : s.active i with
    | false =>
      have hn := (s.rep_none_iff i).2 ⟨hl, ha⟩
      simp [hn] at hr
    | true =>
      obtain ⟨_, hjl, hja, hjc, hpast⟩ := s.rep_activeGhost hl ha hr
      simp only [rep, hjl, Bool.false_eq_true, ite_false, hja, ite_true]
      apply ((firstBelow_spec (s.ghostAt j) (j+1)).2 j).2
      refine ⟨Nat.lt_succ_self j, (ghostAt_spec s j j).2 ⟨hjl, hja, rfl⟩, ?_⟩
      intro k hk
      simpa [ghostAt, hjc] using hpast k hk

theorem retainedGhost_active (s : Sites C) {i : Nat}
    (hl : s.live i = false) (hr : s.rep i = some i) : s.active i = true := by
  cases ha : s.active i with
  | false =>
    rw [(s.rep_none_iff i).2 ⟨hl, ha⟩] at hr
    cases hr
  | true => rfl

theorem retainedGhost_separated (s : Sites C) {i j : Nat}
    (hi : s.rep i = some i) (hj : s.rep j = some j)
    (hil : s.live i = false) (hjl : s.live j = false) (hij : i < j) :
    s.clock i ≠ s.clock j := by
  intro hc
  have hia := s.retainedGhost_active hil hi
  have hja := s.retainedGhost_active hjl hj
  have past := (s.rep_activeGhost hjl hja hj).2.2.2.2 i hij
  have now := (s.ghostAt_spec j i).2 ⟨hil, hia, hc⟩
  simp [now] at past

def effective (s : Sites C) (n : Nat) : List Nat :=
  (List.range n).filter (fun i => decide (s.rep i = some i))

theorem mem_effective (s : Sites C) {n i : Nat} :
    i ∈ s.effective n ↔ i < n ∧ s.rep i = some i := by
  simp [effective, List.mem_filter, List.mem_range]

theorem effective_sorted (s : Sites C) (n : Nat) :
    (s.effective n).Pairwise (· < ·) := List.pairwise_lt_range.filter _

end Sites

structure Tap (R : Type) where
  donor : Nat
  coeff : R

abbrev Bank (R : Type) := Nat → List (Tap R)

def Strict {R : Type} (m : Bank R) : Prop :=
  ∀ i, ∀ t ∈ m i, t.donor < i

def literalBank {R : Type} (a : Nat → Nat → R) : Bank R :=
  fun i => (List.range i).map (fun j => ⟨j, a i j⟩)

theorem literal_strict {R : Type} (a : Nat → Nat → R) :
    Strict (literalBank a) := by
  intro i t ht
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ht
  exact List.mem_range.1 hj

/-- The usual finite row action, allowing parallel taps to a common donor. -/
def eval {R : Type} [Zero R] [Add R] [Mul R] (r : List (Tap R)) (x : Nat → R) : R :=
  r.foldr (fun t z => t.coeff * x t.donor + z) 0

def reroute {C R : Type} [DecidableEq C] (s : Sites C) (t : Tap R) : Option (Tap R) :=
  (s.rep t.donor).map (fun j => ⟨j, t.coeff⟩)

/-- Empty rows at removed indices fill the ambient type only; no test
equation is asserted there. Every retained tap points at a retained donor. -/
def compress {C R : Type} [DecidableEq C] (s : Sites C) (m : Bank R) : Bank R :=
  fun i => if s.rep i = some i then (m i).filterMap (reroute s) else []

theorem compress_tap {C R : Type} [DecidableEq C] (s : Sites C) (m : Bank R)
    {i : Nat} {t : Tap R} (ht : t ∈ compress s m i) :
    s.rep i = some i ∧
      ∃ a ∈ m i, s.rep a.donor = some t.donor ∧ t.coeff = a.coeff := by
  by_cases hi : s.rep i = some i
  · simp only [compress, hi, ite_true, List.mem_filterMap] at ht
    obtain ⟨a, ha, he⟩ := ht
    refine ⟨hi, a, ha, ?_⟩
    cases hr : s.rep a.donor with
    | none => simp [reroute, hr] at he
    | some j =>
      have e : (⟨j, a.coeff⟩ : Tap R) = t := by simpa [reroute, hr] using he
      subst t
      exact ⟨rfl, rfl⟩
  · simp [compress, hi] at ht

theorem compress_strict {C R : Type} [DecidableEq C] (s : Sites C) {m : Bank R}
    (hm : Strict m) : Strict (compress s m) := by
  intro i t ht
  obtain ⟨_, a, ha, hr, _⟩ := compress_tap s m ht
  exact Nat.lt_of_le_of_lt (s.rep_lt_or_eq hr) (hm i a ha)

theorem compress_retainedDonors {C R : Type} [DecidableEq C]
    (s : Sites C) (m : Bank R) {i : Nat} {t : Tap R} (ht : t ∈ compress s m i) :
    s.rep t.donor = some t.donor := by
  obtain ⟨_, _, _, hr, _⟩ := compress_tap s m ht
  exact s.rep_idempotent hr

section Action
variable {C R : Type} [DecidableEq C] [Zero R] [Add R] [Mul R]

theorem eval_filterMap_reroute (s : Sites C) (x : Nat → R)
    (zeroAdd : ∀ a : R, 0 + a = a) (mulZero : ∀ a : R, a * 0 = 0)
    (hSilent : ∀ i, s.rep i = none → x i = 0)
    (hRedirect : ∀ i j, s.rep i = some j → x j = x i)
    (r : List (Tap R)) :
    eval (r.filterMap (reroute s)) x = eval r x := by
  induction r with
  | nil => rfl
  | cons t r ih =>
    cases ht : s.rep t.donor with
    | none =>
      have hw := hSilent t.donor ht
      simpa [eval, reroute, ht, hw, mulZero, zeroAdd] using ih
    | some j =>
      have hw := hRedirect t.donor j ht
      simp [eval, reroute, ht, hw] at ih ⊢
      rw [ih]

theorem compress_preserves (s : Sites C) (m : Bank R) (x z : Nat → R)
    (zeroAdd : ∀ a : R, 0 + a = a) (mulZero : ∀ a : R, a * 0 = 0)
    (hSilent : ∀ i, s.rep i = none → x i = 0)
    (hRedirect : ∀ i j, s.rep i = some j → x j = x i)
    (hEq : ∀ i, eval (m i) x = z i) {i : Nat} (hi : s.rep i = some i) :
    eval (compress s m i) x = z i := by
  simpa [compress, hi, eval_filterMap_reroute s x zeroAdd mulZero hSilent hRedirect] using hEq i

/-- Arbitrary clock multiples p(y)ℓ+q(y)u; the proof need not count the
six rank-three tests or the additional pure input at rank four. -/
def read (s : Sites C) (liveValue : Nat → R) (one ghostValue : R)
    (p q : C → R) (i : Nat) : R :=
  p (s.clock i) * (if s.live i then one else 0) +
    q (s.clock i) * (if s.live i then liveValue i else if s.active i then ghostValue else 0)

theorem read_silent (s : Sites C) (liveValue : Nat → R) (one ghostValue : R)
    (p q : C → R) (zeroAdd : ∀ a : R, 0 + a = a) (mulZero : ∀ a : R, a * 0 = 0)
    {i : Nat} (hi : s.rep i = none) : read s liveValue one ghostValue p q i = 0 := by
  obtain ⟨hl, ha⟩ := (s.rep_none_iff i).mp hi
  simp [read, hl, ha, mulZero, zeroAdd]

theorem read_redirect (s : Sites C) (liveValue : Nat → R) (one ghostValue : R)
    (p q : C → R) {i j : Nat} (h : s.rep i = some j) :
    read s liveValue one ghostValue p q j = read s liveValue one ghostValue p q i := by
  cases hl : s.live i with
  | true =>
    have he := Option.some.inj ((s.rep_live hl).symm.trans h)
    subst j
    rfl
  | false =>
    cases ha : s.active i with
    | false =>
      rw [(s.rep_none_iff i).2 ⟨hl, ha⟩] at h
      cases h
    | true =>
      obtain ⟨_, hjl, hja, hjc, _⟩ := s.rep_activeGhost hl ha h
      simp [read, hl, ha, hjl, hja, hjc]

theorem compress_normalized_test (s : Sites C) (m : Bank R)
    (liveValue : Nat → R) (one ghostValue : R)
    (p q p' q' : C → R)
    (zeroAdd : ∀ a : R, 0 + a = a) (mulZero : ∀ a : R, a * 0 = 0)
    (hEq : ∀ i, eval (m i) (read s liveValue one ghostValue p q) =
      read s liveValue one ghostValue p' q' i) {i : Nat} (hi : s.rep i = some i) :
    eval (compress s m i) (read s liveValue one ghostValue p q) =
      read s liveValue one ghostValue p' q' i := by
  exact compress_preserves s m _ _ zeroAdd mulZero
    (fun _ h => read_silent s liveValue one ghostValue p q zeroAdd mulZero h)
    (fun _ _ h => read_redirect s liveValue one ghostValue p q h)
    hEq hi
end Action


section Chronology
variable {C : Type} [DecidableEq C]

/-- A lower literal index in a sorted schedule is included in any prefix
already containing a higher literal index. -/
theorem mem_take_of_le {l : List Nat} (hs : l.Pairwise (· < ·)) {k i j : Nat}
    (hj : j ∈ l.take k) (hi : i ∈ l) (hle : i ≤ j) : i ∈ l.take k := by
  obtain ⟨v, hv, hvj⟩ := List.mem_iff_getElem.1 hj
  obtain ⟨u, hu, hui⟩ := List.mem_iff_getElem.1 hi
  have hv' : v < l.length := by rw [List.length_take] at hv; omega
  have hvk : v < k := by rw [List.length_take] at hv; omega
  have hvj' : l[v] = j := by simpa only [List.getElem_take] using hvj
  have huv : u ≤ v := by
    by_cases ht : v < u
    · have hc := List.pairwise_iff_getElem.1 hs v u hv' hu ht
      rw [hvj', hui] at hc
      omega
    · omega
  have htake : u < (l.take k).length := by rw [List.length_take]; omega
  exact List.mem_iff_getElem.2 ⟨u, htake, by simpa only [List.getElem_take] using hui⟩

/-- A witness list of k distinct retained physical rows before a barrier
proves both occupancy and the barrier bound for the first k effective rows. -/
theorem take_bounded_by_witness {l w : List Nat} {k bound : Nat}
    (hs : l.Pairwise (· < ·)) (hw : w.Nodup)
    (hwlen : w.length = k) (hsub : w ⊆ l) (hb : ∀ i ∈ w, i ≤ bound) :
    (l.take k).length = k ∧ ∀ i ∈ l.take k, i ≤ bound := by
  have hLen := hw.length_le_of_subset hsub
  constructor
  · rw [List.length_take]
    omega
  · intro i hi
    by_cases hle : i ≤ bound
    · exact hle
    · obtain ⟨v, hv, hvi⟩ := List.mem_iff_getElem.1 hi
      have hv' : v < l.length := by rw [List.length_take] at hv; omega
      have hvk : v < k := by rw [List.length_take] at hv; omega
      have hvi' : l[v] = i := by simpa only [List.getElem_take] using hvi
      have hsmall : w ⊆ l.take v := by
        intro a ha
        have hab : a ≤ bound := hb a ha
        obtain ⟨u, hu, hua⟩ := List.mem_iff_getElem.1 (hsub ha)
        have huv : u < v := by
          by_cases he : u = v
          · subst u
            rw [hvi'] at hua
            omega
          · by_cases ht : v < u
            · have hc := List.pairwise_iff_getElem.1 hs v u hv' hu ht
              rw [hvi', hua] at hc
              omega
            · omega
        have huTake : u < (l.take v).length := by rw [List.length_take]; omega
        exact List.mem_iff_getElem.2 ⟨u, huTake, by simpa only [List.getElem_take] using hua⟩
      have contra := hw.length_le_of_subset hsmall
      rw [List.length_take] at contra
      omega

namespace Sites

theorem effective_starts_terminal (s : Sites C) {n : Nat}
    (hn : 0 < n) (hl : s.live 0 = true) :
    ∃ rest, s.effective n = 0 :: rest := by
  have hmem : 0 ∈ s.effective n := s.mem_effective.2 ⟨hn, s.rep_live hl⟩
  have hs := s.effective_sorted n
  cases hr : s.effective n with
  | nil => simp [hr] at hmem
  | cons k rest =>
    rw [hr] at hmem hs
    rcases List.mem_cons.1 hmem with h | h
    · subst k
      exact ⟨rest, rfl⟩
    · have hk := (List.pairwise_cons.1 hs).1 0 h
      omega

/-- The literal penultimate is retained immediately after the true terminal,
not replaced with a same-clock representative. -/
theorem effective_starts_terminal_penultimate (s : Sites C) {n : Nat}
    (hn : 1 < n) (h0 : s.live 0 = true) (h1 : s.live 1 = true) :
    ∃ rest, s.effective n = 0 :: 1 :: rest := by
  obtain ⟨rest, hrest⟩ := s.effective_starts_terminal (n := n) (by omega) h0
  have hmem : 1 ∈ s.effective n := s.mem_effective.2 ⟨hn, s.rep_live h1⟩
  have hs := s.effective_sorted n
  rw [hrest] at hmem hs
  have hmem' : 1 ∈ rest := by
    rcases List.mem_cons.1 hmem with h | h
    · omega
    · exact h
  cases rest with
  | nil => simp at hmem'
  | cons k tail =>
    rcases List.mem_cons.1 hmem' with h | h
    · subst k
      exact ⟨tail, hrest⟩
    · have hk0 := (List.pairwise_cons.1 hs).1 k (by simp)
      have hk1 := (List.pairwise_cons.1 (List.pairwise_cons.1 hs).2).1 1 h
      omega

def nonterminal (s : Sites C) (n : Nat) : List Nat := (s.effective n).drop 1

theorem mem_nonterminal (s : Sites C) {n i : Nat}
    (hn : 0 < n) (hl : s.live 0 = true) :
    i ∈ s.nonterminal n ↔ 0 < i ∧ i < n ∧ s.rep i = some i := by
  obtain ⟨rest, hrest⟩ := s.effective_starts_terminal hn hl
  have hs := s.effective_sorted n
  rw [hrest] at hs
  change i ∈ (s.effective n).drop 1 ↔ _
  rw [hrest]
  change i ∈ rest ↔ _
  constructor
  · intro hi
    have hfull : i ∈ s.effective n := by rw [hrest]; exact List.mem_cons_of_mem _ hi
    exact ⟨(List.pairwise_cons.1 hs).1 i hi, s.mem_effective.1 hfull⟩
  · intro ⟨hi0, hi, hkeep⟩
    have hfull := s.mem_effective.2 ⟨hi, hkeep⟩
    rw [hrest] at hfull
    rcases List.mem_cons.1 hfull with h | h
    · omega
    · exact h

/-- Lift a calibrated prefix of ordinary representatives to all original
physical rows through the final calibrated representative. -/
theorem lift_calibration (s : Sites C) {n k cut : Nat} (P : Nat → Prop)
    (hcut : cut ∈ (s.effective n).take k)
    (hkept : ∀ i ∈ (s.effective n).take k, s.live i = true ∧ P i)
    (hsilent : ∀ i, s.live i = false → s.active i = false → P i) :
    ∀ i ≤ cut, P i := by
  intro i hi
  have hMem := s.mem_effective.1 (List.mem_of_mem_take hcut)
  have hin : i < n := by omega
  have kept : ∀ j ≤ cut, j < n → s.rep j = some j → s.live j = true ∧ P j := by
    intro j hle hj hrep
    exact hkept j (mem_take_of_le (s.effective_sorted n) hcut
      (s.mem_effective.2 ⟨hj, hrep⟩) hle)
  cases hl : s.live i with
  | true => exact (kept i hi hin (s.rep_live hl)).2
  | false =>
    cases ha : s.active i with
    | false => exact hsilent i hl ha
    | true =>
      cases hr : s.rep i with
      | none =>
        have hc := ((s.rep_none_iff i).1 hr).2
        simp [ha] at hc
      | some j =>
        obtain ⟨hji, hjl, _, _, _⟩ := s.rep_activeGhost hl ha hr
        have hgood := (kept j (by omega) (by omega) (s.rep_idempotent hr)).1
        simp [hjl] at hgood

end Sites

/-- The true original six-site Lobatto witnesses. The barrier is the
latest interior in reverse, i.e. the earliest original interior. -/
structure FourInteriors (s : Sites C) (n : Nat) where
  interiors : List Nat
  barrier : Nat
  origin : Nat
  four : interiors.length = 4
  nodup : interiors.Nodup
  terminal_lt : 0 < n
  terminal_live : s.live 0 = true
  origin_later : barrier < origin
  literal : ∀ i ∈ interiors, 0 < i ∧ i ≤ barrier ∧ i < n ∧ s.live i = true
  distinct : ∀ i ∈ interiors, ∀ j ∈ interiors, i ≠ j → s.clock i ≠ s.clock j
  onlyLive : ∀ i < n, s.live i = true → i = 0 ∨ i = origin ∨ i ∈ interiors

theorem four_effective (s : Sites C) {n : Nat} (band : FourInteriors s n)
    (hActive : ∀ i ∈ band.interiors, s.active i = true)
    (hPeer : ∀ g < n, s.live g = false → s.active g = true →
      (∃ i ∈ band.interiors, s.clock g = s.clock i) → band.barrier < g) :
    let front := (s.nonterminal n).take 4
    front.length = 4 ∧ (∀ i ∈ front, s.active i = true) ∧
      front.Pairwise (fun i j => s.clock i ≠ s.clock j) := by
  have hs : (s.nonterminal n).Pairwise (· < ·) := (s.effective_sorted n).drop
  have wsub : band.interiors ⊆ s.nonterminal n := by
    intro i hi
    obtain ⟨hi0, _, hin, hil⟩ := band.literal i hi
    exact (s.mem_nonterminal band.terminal_lt band.terminal_live).2 ⟨hi0, hin, s.rep_live hil⟩
  obtain ⟨hLen, hBound⟩ := take_bounded_by_witness hs band.nodup band.four wsub
    (fun i hi => (band.literal i hi).2.1)
  have hSite : ∀ i ∈ (s.nonterminal n).take 4, 0 < i ∧ i < n ∧ s.rep i = some i :=
    fun _ hi => (s.mem_nonterminal band.terminal_lt band.terminal_live).1 (List.mem_of_mem_take hi)
  have hIsInterior : ∀ i ∈ (s.nonterminal n).take 4, s.live i = true → i ∈ band.interiors := by
    intro i hi hl
    obtain ⟨hi0, hn, _⟩ := hSite i hi
    have hb := hBound i hi
    have ho := band.origin_later
    rcases band.onlyLive i hn hl with he | he | hmem
    · omega
    · omega
    · exact hmem
  have hIsActive : ∀ i ∈ (s.nonterminal n).take 4, s.active i = true := by
    intro i hi
    cases hl : s.live i with
    | false => exact s.retainedGhost_active hl (hSite i hi).2.2
    | true => exact hActive i (hIsInterior i hi hl)
  have hDistinct : ∀ i ∈ (s.nonterminal n).take 4,
      ∀ j ∈ (s.nonterminal n).take 4, i < j → s.clock i ≠ s.clock j := by
    intro i hi j hj ht
    cases hil : s.live i <;> cases hjl : s.live j
    · exact s.retainedGhost_separated (hSite i hi).2.2 (hSite j hj).2.2 hil hjl ht
    · intro hc
      have contra := hPeer i (hSite i hi).2.1 hil (hIsActive i hi) ⟨j, hIsInterior j hj hjl, hc⟩
      have hb := hBound i hi
      omega
    · intro hc
      have contra := hPeer j (hSite j hj).2.1 hjl (hIsActive j hj) ⟨i, hIsInterior i hi hil, hc.symm⟩
      have hb := hBound j hj
      omega
    · exact band.distinct i (hIsInterior i hi hil) j (hIsInterior j hj hjl) (by omega)
  refine ⟨hLen, hIsActive, List.pairwise_iff_getElem.2 ?_⟩
  intro i j hi hj hij
  have hF : ((s.nonterminal n).take 4).Pairwise (· < ·) := hs.take
  exact hDistinct _ (List.mem_iff_getElem.2 ⟨i, hi, rfl⟩)
    _ (List.mem_iff_getElem.2 ⟨j, hj, rfl⟩)
    (List.pairwise_iff_getElem.1 hF i j hi hj hij)

omit [DecidableEq C] in
/-- A nonzero cardinal corrected from a zero literal live tap forces every
active ghost of that interior mark before the earliest original interior. -/
theorem actual_cardinal_chronology {R : Type} [Zero R] [Add R] [Mul R]
    (s : Sites C) {n : Nat} (band : FourInteriors s n)
    (a : Nat → Nat → R) (h : Nat → R) (q : C → R) (card : Nat → R)
    (zeroAdd : ∀ x : R, 0 + x = x)
    (zeroMul : ∀ x : R, 0 * x = 0) (mulZero : ∀ x : R, x * 0 = 0)
    (mulNeZero : ∀ {x y : R}, x ≠ 0 → y ≠ 0 → x * y ≠ 0)
    (strictForward : ∀ i j, j ≤ i → a i j = 0)
    (active : ∀ i, s.active i = true ↔ h i ≠ 0)
    (ghostTap : ∀ g < n, s.live g = false → a band.barrier g = h g * q (s.clock g))
    (liveCardinal : ∀ i ∈ band.interiors, a band.barrier i = h i * q (s.clock i) + card i)
    (cardinalNe : ∀ i ∈ band.interiors, card i ≠ 0) :
    (∀ i ∈ band.interiors, s.active i = true) ∧
    (∀ g < n, s.live g = false → s.active g = true →
      (∃ i ∈ band.interiors, s.clock g = s.clock i) → band.barrier < g) := by
  have hProduct : ∀ i ∈ band.interiors, h i * q (s.clock i) ≠ 0 := by
    intro i hi hz
    have hh := liveCardinal i hi
    rw [strictForward band.barrier i (band.literal i hi).2.1, hz, zeroAdd] at hh
    exact cardinalNe i hi hh.symm
  constructor
  · intro i hi
    apply (active i).2
    intro hz
    exact hProduct i hi (by rw [hz, zeroMul])
  · intro g hg hgl hga ⟨i, hi, hc⟩
    have hq : q (s.clock i) ≠ 0 := by
      intro hzero
      exact hProduct i hi (by rw [hzero, mulZero])
    have hne := mulNeZero ((active g).1 hga) hq
    have htap := ghostTap g hg hgl
    rw [hc] at htap
    by_cases hb : band.barrier < g
    · exact hb
    · rw [strictForward band.barrier g (by omega)] at htap
      exact False.elim (hne htap.symm)

end Chronology


section Compact

variable {R : Type}

/-- Replace literal retained indices by their genuine consecutive ranks. -/
def atRank [Zero R] (schedule : List Nat) (x : Nat → R) (i : Nat) : R :=
  (schedule[i]?).elim 0 x

def rankTap (schedule : List Nat) (t : Tap R) : Tap R :=
  ⟨schedule.idxOf t.donor, t.coeff⟩

def compact (schedule : List Nat) (m : Bank R) : Bank R :=
  fun i => (schedule[i]?).elim [] (fun j => (m j).map (rankTap schedule))

theorem atRank_idxOf [Zero R] {schedule : List Nat} {j : Nat}
    (h : j ∈ schedule) (x : Nat → R) :
    atRank schedule x (schedule.idxOf j) = x j := by
  have hlt := List.idxOf_lt_length_iff.2 h
  have hval : schedule[schedule.idxOf j]? = some j :=
    List.getElem?_eq_some_iff.2 ⟨hlt, List.getElem_idxOf hlt⟩
  simp [atRank, hval]

theorem eval_rankTaps [Zero R] [Add R] [Mul R] (schedule : List Nat)
    (r : List (Tap R)) (x : Nat → R) (h : ∀ t ∈ r, t.donor ∈ schedule) :
    eval (r.map (rankTap schedule)) (atRank schedule x) = eval r x := by
  induction r with
  | nil => rfl
  | cons t r ih =>
    have hT := h t (by simp)
    have hR : ∀ z ∈ r, z.donor ∈ schedule := fun z hz => h z (List.mem_cons_of_mem _ hz)
    have heval := ih hR
    have hval := atRank_idxOf hT x
    simp only [List.map_cons, eval, List.foldr_cons, rankTap] at heval ⊢
    rw [hval, heval]

theorem compact_strict {schedule : List Nat} {m : Bank R}
    (sorted : schedule.Pairwise (· < ·)) (strict : Strict m)
    (allDonors : ∀ j ∈ schedule, ∀ t ∈ m j, t.donor ∈ schedule) :
    Strict (compact schedule m) := by
  intro i t ht
  cases he : schedule[i]? with
  | none => simp [compact, he] at ht
  | some j =>
    have ⟨hi, hij⟩ := List.getElem?_eq_some_iff.1 he
    simp only [compact, he, Option.elim_some, List.mem_map] at ht
    obtain ⟨a, ha, rfl⟩ := ht
    have hj : j ∈ schedule := List.mem_iff_getElem.2 ⟨i, hi, hij⟩
    have hD := allDonors j hj a ha
    have hk := List.idxOf_lt_length_iff.2 hD
    have hget := List.getElem_idxOf hk
    have hlt := strict j a ha
    change schedule.idxOf a.donor < i
    by_cases hs : i < schedule.idxOf a.donor
    · have contra := List.pairwise_iff_getElem.1 sorted i _ hi hk hs
      rw [hij, hget] at contra
      omega
    · by_cases eq : schedule.idxOf a.donor = i
      · have heq : schedule[schedule.idxOf a.donor]? = some a.donor :=
          List.getElem?_eq_some_iff.2 ⟨hk,hget⟩
        rw [eq,he] at heq
        have h := Option.some.inj heq
        omega
      · omega

theorem compact_eval [Zero R] [Add R] [Mul R]
    (schedule : List Nat) (m : Bank R) (x : Nat → R) {i j : Nat}
    (hsite : schedule[i]? = some j)
    (hDonors : ∀ t ∈ m j, t.donor ∈ schedule) :
    eval (compact schedule m i) (atRank schedule x) = eval (m j) x := by
  simpa [compact, hsite] using eval_rankTaps schedule (m j) x hDonors

theorem compress_donor_in_effective {C : Type} [DecidableEq C]
    (s : Sites C) (m : Bank R) (hStrict : Strict m) {n i : Nat}
    (hi : i ∈ s.effective n) {t : Tap R} (ht : t ∈ compress s m i) :
    t.donor ∈ s.effective n := by
  have hle := compress_strict s hStrict i t ht
  have hin := (s.mem_effective.1 hi).1
  exact s.mem_effective.2 ⟨by omega, compress_retainedDonors s m ht⟩

theorem compact_compress_strict {C : Type} [DecidableEq C]
    (s : Sites C) (m : Bank R) (hStrict : Strict m) (n : Nat) :
    Strict (compact (s.effective n) (compress s m)) :=
  compact_strict (s.effective_sorted n) (compress_strict s hStrict)
    (fun _ hi _ ht => compress_donor_in_effective s m hStrict hi ht)

/-- Every finite original normalized test is inherited by the true
consecutive effective bank at that rank. No input equation is required
outside the physical range, nor any conclusion at a removed row. -/
theorem compact_compress_normalized_test {C : Type} [DecidableEq C]
    [Zero R] [Add R] [Mul R]
    (s : Sites C) (m : Bank R) (hStrict : Strict m) (n : Nat)
    (liveValue : Nat → R) (one ghostValue : R) (p q p' q' : C → R)
    (zeroAdd : ∀ a : R, 0 + a = a) (mulZero : ∀ a : R, a * 0 = 0)
    (hEq : ∀ i < n, eval (m i) (read s liveValue one ghostValue p q) =
      read s liveValue one ghostValue p' q' i) {i j : Nat}
    (hsite : (s.effective n)[i]? = some j) :
    eval (compact (s.effective n) (compress s m) i)
        (atRank (s.effective n) (read s liveValue one ghostValue p q)) =
      atRank (s.effective n) (read s liveValue one ghostValue p' q') i := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.1 hsite
  have hj : j ∈ s.effective n := List.mem_iff_getElem.2 ⟨i, hi, he⟩
  rw [compact_eval (s.effective n) _ _ hsite
      (fun _ ht => compress_donor_in_effective s m hStrict hj ht)]
  obtain ⟨hj', hrep⟩ := s.mem_effective.1 hj
  simp only [compress, hrep, ite_true]
  rw [atRank,hsite,Option.elim_some,
      eval_filterMap_reroute s _ zeroAdd mulZero
        (fun _ h => read_silent s liveValue one ghostValue p q zeroAdd mulZero h)
        (fun _ _ h => read_redirect s liveValue one ghostValue p q h)]
  exact hEq j hj'

end Compact

section OriginalPropagation

variable {R : Type} [Zero R] [Add R] [Mul R]

theorem eval_eq_zero_at_zero_donors (r : List (Tap R)) (x : Nat → R)
    (zeroAdd : ∀ a : R, 0 + a = a) (mulZero : ∀ a : R, a * 0 = 0)
    (hZero : ∀ t ∈ r, x t.donor = 0) : eval r x = 0 := by
  induction r with
  | nil => rfl
  | cons t r ih =>
    have hT := hZero t (by simp)
    have hR : ∀ z ∈ r, x z.donor = 0 := fun z hz => hZero z (List.mem_cons_of_mem _ hz)
    simpa [eval, hT, mulZero, zeroAdd] using ih hR

/-- Propagation on the whole unmodified strict bank. The diagonal need
not be nonzero at clock zero; the local cancellation hypothesis allows
the test vector to be zero there already. -/
theorem original_zero_of_diagonal
    (m : Bank R) (hm : Strict m) (x d : Nat → R) {n : Nat}
    (zeroAdd : ∀ a : R, 0 + a = a) (mulZero : ∀ a : R, a * 0 = 0)
    (hEq : ∀ i < n, eval (m i) x = d i * x i)
    (cancel : ∀ i < n, d i * x i = 0 → x i = 0) :
    ∀ i < n, x i = 0 := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have hZero := eval_eq_zero_at_zero_donors (m i) x zeroAdd mulZero
      (fun t ht => ih t.donor (hm i t ht) (Nat.lt_trans (hm i t ht) hi))
    exact cancel i hi ((hEq i hi).symm.trans hZero)

end OriginalPropagation

-- A test with an inactive ghost just after the opening, an active
-- terminal-clock ghost, and a later duplicate of that ghost.
private def testSites : Sites Nat :=
  ⟨fun i => if i = 5 ∨ i = 8 then 0 else if i = 7 then 3 else i,
    fun i => i == 0 || i == 1 || i == 3 || i == 4 || i == 6 || i == 9,
    fun i => i == 1 || i == 3 || i == 4 || i == 5 || i == 6 || i == 7 || i == 8⟩

example : testSites.effective 10 = [0,1,3,4,5,6,7,9] := by decide
example : (testSites.nonterminal 10).take 4 = [1,3,4,5] := by decide

#print axioms Sites.rep_idempotent
#print axioms compact_compress_strict
#print axioms compact_compress_normalized_test
#print axioms Sites.lift_calibration
#print axioms actual_cardinal_chronology
#print axioms four_effective
#print axioms original_zero_of_diagonal

end RKCert.ReviewedNative.ERK10RankZeroReverseBank
