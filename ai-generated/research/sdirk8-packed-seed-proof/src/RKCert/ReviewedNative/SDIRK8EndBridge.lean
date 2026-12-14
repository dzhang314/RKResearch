module

public import RKCert.ReviewedNative.SDIRK8EndMoments
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

public section

/-! Six generators suffice for the two end packets. A paired column
stores the physical column and its *model primitive*, both evaluated at
the nodes. The middle discrepancy is linear in either paired column.
A single two-by-two change of variables therefore serves on both sides. -/
namespace RKResearch.Certified.SDIRK8WordPackets

open scoped Matrix

variable {K : Type*} [Field K]

/-- The only primitive actions needed before taking the middle letter. -/
structure PacketActions (B : Matrix (Fin 10) (Fin 10) K) (x g : Fin 10 → K) : Prop where
  p0 : B *ᵥ powerCol x 0 = powerCol x 1
  p1 : B *ᵥ powerCol x 1 = (1/2 : K) • (powerCol x 2 + defectCol x g 0)
  p2 : B *ᵥ powerCol x 2 = (1/3 : K) • powerCol x 3 +
    (1/6 : K) • (defectCol x g 1 + (3 : K) • defectCol x g 0)
  e0 : B *ᵥ defectCol x g 0 =
    (3/2 : K) • defectCol x g 0 + (-1/2 : K) • defectCol x g 1

private inductive Atom (x g : Col K) (d : ℕ) : Cell K → Prop where
  | p (n : ℕ) (h : n ≤ d) : Atom x g d (pc x n)
  | e (n : ℕ) (h : n+2 ≤ d) : Atom x g d (ec x g n)

private inductive Space (x g : Col K) (d : ℕ) : Col K → Prop where
  | atom {t : Cell K} (h : Atom x g d t) : Space x g d t.1
  | add {u v : Col K} (hu : Space x g d u) (hv : Space x g d v) : Space x g d (u+v)
  | scale (c : K) {u : Col K} (hu : Space x g d u) : Space x g d (c • u)

variable {B : Matrix (Fin 10) (Fin 10) K} {b x g u : Col K} {z a : K} {d k : ℕ}

private theorem Space.p (n : ℕ) (h : n ≤ d) : Space x g d (powerCol x n) :=
  Space.atom (.p n h)

private theorem Space.e (n : ℕ) (h : n+2 ≤ d) : Space x g d (defectCol x g n) :=
  Space.atom (.e n h)

private theorem Space.up (s : Space x g d u) (h : d ≤ k) : Space x g k u := by
  induction s with
  | atom t =>
    cases t with
    | p n hn => exact .p n (hn.trans h)
    | e n hn => exact .e n (hn.trans h)
  | add _ _ i j => exact .add i j
  | scale c _ i => exact .scale c i

private theorem Space.clock (s : Space x g d u) : Space x g (d+1) (u*x) := by
  induction s with
  | atom t =>
    cases t with
    | p n hn =>
      change Space x g _ (powerCol x n * x)
      rw [← powerCol_succ]
      exact .p _ (by omega)
    | e n hn =>
      change Space x g _ (defectCol x g n * x)
      rw [← defectCol_succ]
      exact .e _ (by omega)
  | add _ _ i j => rw [add_mul]; exact .add i j
  | scale c _ i => rw [smul_mul_assoc]; exact .scale c i

private theorem Space.primitive (s : Space x g d u) (A : PacketActions B x g) (h : d ≤ 2) :
    Space x g (d+1) (B *ᵥ u) := by
  induction s with
  | atom t =>
    cases t with
    | p n hn =>
      change Space x g _ (B *ᵥ powerCol x n)
      obtain rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 := by omega
      · rw [A.p0]; exact .p 1 (by omega)
      · rw [A.p1]; exact .scale _ (.add (.p 2 (by omega)) (.e 0 (by omega)))
      · rw [A.p2]
        exact .add (.scale _ (.p 3 (by omega)))
          (.scale _ (.add (.e 1 (by omega)) (.scale _ (.e 0 (by omega)))))
    | e n hn =>
      have hn' : n = 0 := by omega
      subst n
      change Space x g _ (B *ᵥ defectCol x g 0)
      rw [A.e0]
      exact .add (.scale _ (.e 0 (by omega))) (.scale _ (.e 1 (by omega)))
  | add _ _ i j => rw [Matrix.mulVec_add]; exact .add i j
  | scale c _ i => rw [Matrix.mulVec_smul]; exact .scale c i

private theorem Space.advance (s : Space x g d u) (A : PacketActions B x g)
    (h : d ≤ 2) (z : K) (q : Bool) : Space x g (d+1) (pull B x z u q) := by
  cases q with
  | false => exact s.primitive A h
  | true =>
    have e : pull B x z u true = z • u + (-1 : K) • (u*x) := by
      funext i
      simp only [pull, Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e]
    exact .add (.scale _ (s.up (by omega))) (.scale _ s.clock)

private theorem Space.vanish (M : PacketMoments b x g z) (s : Space x g d u)
    (n : ℕ) (h : d+n ≤ 5) : read b u (defectCol x g n) = 0 := by
  induction s with
  | atom t =>
    cases t with
    | p k hk => exact M.single_read k n (by omega)
    | e k hk => exact M.double_read k n (by omega)
  | add _ _ i j => rw [read_ladd, i, j, add_zero]
  | scale c _ i => rw [read_lsmul, i, mul_zero]

private def gap (B : Matrix (Fin 10) (Fin 10) K) (b u : Col K) (v : Cell K) : K :=
  read b u (B *ᵥ v.1) - read b u v.2

private noncomputable def leftGap (B : Matrix (Fin 10) (Fin 10) K) (b : Col K) (v : Cell K) :
    Cell K →ₗ[K] K where
  toFun t := gap B b t.1 v
  map_add' t w := by simp only [gap, Prod.fst_add, read_ladd]; ring
  map_smul' c t := by
    change gap B b (c • t.1) v = c * gap B b t.1 v
    simp only [gap, read_lsmul, mul_sub]

private noncomputable def rightGap (B : Matrix (Fin 10) (Fin 10) K) (b u : Col K) :
    Cell K →ₗ[K] K where
  toFun := gap B b u
  map_add' t w := by
    simp only [gap, Prod.fst_add, Prod.snd_add, Matrix.mulVec_add, read_radd]
    ring
  map_smul' c t := by
    change gap B b u (c • t) = c * gap B b u t
    simp only [gap, Prod.smul_fst, Prod.smul_snd, Matrix.mulVec_smul, read_rsmul, mul_sub]

private theorem gap_p (B : Matrix (Fin 10) (Fin 10) K) (b u x : Col K) (n : ℕ) :
    gap B b u (pc x n) =
      read b u (B *ᵥ powerCol x n) - read b u (powerCol x (n+1)) / ((n+1 : ℕ) : K) := by
  simp only [gap, pc, read_rsmul]
  ring

private theorem gap_e (B : Matrix (Fin 10) (Fin 10) K) (b u x g : Col K) (n : ℕ) :
    gap B b u (ec x g n) = read b u (B *ᵥ defectCol x g n) := by
  simp only [gap, ec, read, dotProduct_zero, sub_zero]

private theorem Space.pay (s : Space x g d u) {v : Cell K}
    (h : ∀ t, Atom x g d t → gap B b t.1 v = 0) : gap B b u v = 0 := by
  induction s with
  | atom t => exact h _ t
  | add _ _ i j =>
    simp only [gap, read_ladd] at i j ⊢
    linear_combination i + j
  | scale c _ i =>
    simp only [gap, read_lsmul] at i ⊢
    linear_combination c*i

private theorem low_power (A : PacketActions B x g) (n : ℕ) (hn : n ≤ 2)
    (kill : ∀ j : ℕ, j+2 ≤ n+1 → read b u (defectCol x g j) = 0) :
    read b u (B *ᵥ powerCol x n) = read b u (powerCol x (n+1)) / ((n+1 : ℕ) : K) := by
  obtain rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  · rw [A.p0]; norm_num
  · rw [A.p1, read_rsmul, read_radd, kill 0 (by decide), add_zero]
    change (1/2 : K) * read b u (powerCol x 2) = read b u (powerCol x 2) / ((2 : ℕ) : K)
    rw [Nat.cast_ofNat, div_mul_eq_mul_div, one_mul]
  · rw [A.p2, read_radd, read_rsmul, read_rsmul, read_radd, read_rsmul,
      kill 1 (by decide), kill 0 (by decide), mul_zero, add_zero, mul_zero, add_zero]
    change (1/3 : K) * read b u (powerCol x 3) = read b u (powerCol x 3) / ((3 : ℕ) : K)
    rw [Nat.cast_ofNat, div_mul_eq_mul_div, one_mul]

private theorem low_error (A : PacketActions B x g)
    (kill : ∀ j : ℕ, j ≤ 1 → read b u (defectCol x g j) = 0) :
    read b u (B *ᵥ defectCol x g 0) = 0 := by
  rw [A.e0, read_radd, read_rsmul, read_rsmul, kill 0 (by decide), kill 1 (by decide),
    mul_zero, mul_zero, add_zero]

private theorem low_right (A : PacketActions B x g) (h : k ≤ 2)
    (kill : ∀ j : ℕ, j+2 ≤ k+1 → read b u (defectCol x g j) = 0)
    (v : Cell K) (hv : Atom x g k v) : gap B b u v = 0 := by
  cases hv with
  | p n hn =>
    rw [gap_p, low_power A n (by omega) (fun j hj => kill j (by omega)), sub_self]
  | e n hn =>
    have hn' : n = 0 := by omega
    subst n
    rw [gap_e]
    exact low_error A (fun j hj => kill j (by omega))

section Middle
variable [CharZero K]

private theorem low_left (M : PacketMoments b x g z) (A : PacketActions B x g)
    (adj : ∀ u v, read b u (B *ᵥ v) = read b (B *ᵥ u) v)
    (h : d ≤ 2) (cap : d+k ≤ 6) (t : Cell K) (ht : Atom x g d t)
    (v : Cell K) (hv : Atom x g k v) : gap B b t.1 v = 0 := by
  have flip (u v : Col K) : read b u (B *ᵥ v) = read b v (B *ᵥ u) :=
    (adj u v).trans (M.symm_read _ _)
  cases ht with
  | p j hj =>
    change gap B b (powerCol x j) v = 0
    cases hv with
    | p n hn =>
      rw [gap_p, flip, low_power A j (by omega) (fun i hi => M.single_read n i (by omega)),
        M.symm_read (powerCol x n) (powerCol x (j+1)), M.primitive_read j n (by omega), sub_self]
    | e n hn =>
      rw [gap_e, flip, low_power A j (by omega) (fun i hi => M.double_read n i (by omega)),
        M.symm_read, M.single_read (j+1) n (by omega), zero_div]
  | e j hj =>
    have hj' : j = 0 := by omega
    subst j
    change gap B b (defectCol x g 0) v = 0
    cases hv with
    | p n hn =>
      rw [gap_p, flip, low_error A (fun i hi => M.single_read n i (by omega)),
        M.symm_read, M.single_read (n+1) 0 (by omega), zero_div, sub_zero]
    | e n hn =>
      rw [gap_e, flip]
      exact low_error A (fun i hi => M.double_read n i (by omega))

private theorem space_lift (x g : Col K) (a : K) (i : Bool) : Space x g 3 (lift x g a i) := by
  change Space x g 3 (lc x g a i).1
  cases i <;> first | rw [(coordinates x g a).1] | rw [(coordinates x g a).2]
  all_goals
    simp only [Prod.fst_add, Prod.smul_fst, pc, ec]
    exact .add (.add (.add (.add (.add (.scale _ (.p 0 (by decide))) (.scale _ (.p 1 (by decide))))
      (.scale _ (.p 2 (by decide)))) (.scale _ (.e 0 (by decide))))
      (.scale _ (.p 3 (by decide)))) (.scale _ (.e 1 (by decide)))

/-- The same determinant -9 changes coordinates on either slot.
No independence hypothesis on the six physical columns is needed. -/
private theorem six (L : Cell K →ₗ[K] K)
    (lo : ∀ t, Atom x g 2 t → L t = 0) (hi : ∀ i, L (lc x g a i) = 0)
    (v : Cell K) (hv : Atom x g 3 v) : L v = 0 := by
  have f := hi false
  have q := hi true
  rw [(coordinates x g a).1] at f
  rw [(coordinates x g a).2] at q
  simp only [map_add, map_smul, smul_eq_mul, lo _ (.p 0 (by decide)), lo _ (.p 1 (by decide)),
    lo _ (.p 2 (by decide)), lo _ (.e 0 (by decide)), mul_zero, zero_add] at f q
  cases hv with
  | p n hn =>
    by_cases hl : n ≤ 2
    · exact lo _ (.p n hl)
    have ht : n = 3 := by omega
    subst n
    linear_combination (5/9 : K)*f + (17/54 : K)*q
  | e n hn =>
    by_cases hl : n+2 ≤ 2
    · exact lo _ (.e n hl)
    have ht : n = 1 := by omega
    subst n
    linear_combination (2/9 : K)*f - (2/27 : K)*q

private theorem middle (M : PacketMoments b x g z) (A : PacketActions B x g)
    (adj : ∀ u v, read b u (B *ᵥ v) = read b (B *ᵥ u) v)
    (C : CenterMatch B b x g a) (s : Space x g 3 u) (v : Cell K) (hv : Atom x g 3 v) :
    gap B b u v = 0 := by
  have rows (i : Bool) : gap B b (lift x g a i) v = 0 := by
    refine six (x := x) (g := g) (a := a) (rightGap B b (lift x g a i)) ?_ ?_ v hv
    · exact low_right A (by decide : 2 ≤ 2)
        (fun j hj => (space_lift x g a i).vanish M j (by omega))
    · exact fun j => sub_eq_zero.mpr (C i j)
  apply s.pay
  exact six (x := x) (g := g) (a := a) (leftGap B b v)
    (fun t ht => low_left M A adj (by decide : 2 ≤ 2) (by decide : 2+3 ≤ 6) t ht v hv) rows

end Middle

/-- A left column acts on monomials as the scalar fold does, and kills
the extra defect channel. Each transported letter spends one unit. -/
private structure Tracks (b x g : Col K) (k : ℕ) (u : Col K) (m : ℕ → K) : Prop where
  plain : ∀ n : ℕ, n ≤ k → read b u (powerCol x n) = m (n+1)
  error : ∀ n : ℕ, n+2 ≤ k → read b u (defectCol x g n) = 0

variable {m : ℕ → K}

private theorem Tracks.down (h : Tracks b x g k u m) (hd : d ≤ k) : Tracks b x g d u m :=
  ⟨fun n hn => h.plain n (hn.trans hd), fun n hn => h.error n (hn.trans hd)⟩

private theorem Tracks.advance (h : Tracks b x g (k+1) u m)
    (mirror : ∀ i, x i + x i.rev = z)
    (adj : ∀ u v, read b u (B *ᵥ v) = read b (B *ᵥ u) v)
    (paid : ∀ v, Atom x g k v → gap B b u v = 0) (q : Bool) :
    Tracks b x g k (pull B x z u q) (modelPull m q) := by
  constructor
  · intro n hn
    rw [← weighted_adjoint mirror adj]
    cases q with
    | false =>
      have eq := paid _ (.p n hn)
      rw [gap_p, h.plain (n+1) (by omega)] at eq
      exact sub_eq_zero.mp eq
    | true =>
      rw [step, ← powerCol_succ]
      exact h.plain (n+1) (by omega)
  · intro n hn
    rw [← weighted_adjoint mirror adj]
    cases q with
    | false =>
      have eq := paid _ (.e n hn)
      rw [gap_e] at eq
      exact eq
    | true =>
      rw [step, ← defectCol_succ]
      exact h.error (n+1) (by omega)

/-- The right suffix never spends more than three units. After its first
letter only the four low columns can be tested, whatever the left vector. -/
private theorem right_packet (A : PacketActions B x g)
    (mirror : ∀ i, x i + x i.rev = z)
    (adj : ∀ u v, read b u (B *ᵥ v) = read b (B *ᵥ u) v)
    (r : List Bool) (hr : r.length ≤ 3) (h : Tracks b x g r.length u m) :
    read b u (r.foldr (step B x) 1) = modelRead m (r.foldr modelStep (1,1)) := by
  induction r generalizing u m with
  | nil =>
    simpa only [List.foldr_nil, modelRead, Nat.cast_one, div_one, powerCol_zero] using
      h.plain 0 (by decide)
  | cons q r ih =>
    rw [List.length_cons] at hr h
    rw [List.foldr_cons, List.foldr_cons, weighted_adjoint mirror adj, model_adjoint]
    exact ih (by omega) (h.advance mirror adj (low_right A (by omega) h.error) q)

variable [CharZero K]

/-- At most three letters on the left leave four units, allowing one
middle letter before a full three-letter suffix. -/
private theorem left_packet (M : PacketMoments b x g z) (A : PacketActions B x g)
    (mirror : ∀ i, x i + x i.rev = z)
    (adj : ∀ u v, read b u (B *ᵥ v) = read b (B *ᵥ u) v)
    (l : List Bool) (hl : d+l.length ≤ 3)
    (s : Space x g d u) (h : Tracks b x g (4+l.length) u m) :
    Space x g 3 (l.foldl (pull B x z) u) ∧
    Tracks b x g 4 (l.foldl (pull B x z) u) (l.foldl modelPull m) := by
  induction l generalizing d u m with
  | nil => exact ⟨s.up (by simpa only [List.length_nil, Nat.add_zero] using hl), h⟩
  | cons q l ih =>
    rw [List.length_cons] at hl h
    have pay (v : Cell K) (hv : Atom x g (4+l.length) v) : gap B b u v = 0 :=
      s.pay (fun t ht => low_left M A adj (by omega) (by omega) t ht v hv)
    exact ih (d := d+1) (by omega) (s.advance A (by omega) z q) (h.advance mirror adj pay q)

/-- No word enumeration: the exceptional center is a single two-by-two
comparison, used twice with the same six-generator change of basis. -/
theorem endPacketMatch_of_center
    {B : Matrix (Fin 10) (Fin 10) K} {b x g : Fin 10 → K} {z a : K}
    (M : PacketMoments b x g z) (A : PacketActions B x g)
    (adj : ∀ u v, read b u (B *ᵥ v) = read b (B *ᵥ u) v)
    (C : CenterMatch B b x g a) : EndPacketMatch B b x z := by
  have mirror (i : Fin 10) : x i + x i.rev = z := by rw [M.mirror, add_sub_cancel]
  have seed : Tracks b x g 7 1 (modelSeed z) := by
    constructor
    · intro n hn
      simpa only [powerCol_zero, modelSeed, Nat.add_sub_cancel] using M.zero_read n hn
    · intro n hn
      rw [← powerCol_zero x]
      exact M.single_read 0 n (by omega)
  have start : Space x g 0 (1 : Fin 10 → K) := by
    rw [← powerCol_zero x]
    exact .p 0 (by decide)
  intro l r q hl hr
  obtain ⟨s,h⟩ := left_packet M A mirror adj l (d := 0) (by omega) start
    (seed.down (by omega))
  cases q with
  | none => exact right_packet A mirror adj r hr (h.down (by omega))
  | some c =>
    change read b _ (step B x c _) = modelRead _ (modelStep c _)
    rw [weighted_adjoint mirror adj, model_adjoint]
    exact right_packet A mirror adj r hr
      ((h.advance mirror adj (middle M A adj C s) c).down hr)

end RKResearch.Certified.SDIRK8WordPackets
