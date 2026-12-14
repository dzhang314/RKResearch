module

public import RKCert.ReviewedNative.ClockIntervalPacking
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # A shared geometric clock grid

N controls the seed and right-end spacing, D controls scales and local path
length, and T counts depth bands. Negative-row filtering can shorten D
and weaken the left shrink without changing the counted lanes. -/
namespace RKResearch.Certified.FiniteLanePacking

variable {K : Type*} [Field K]

noncomputable def scaleClock (j : ℕ) : K := 1/(8:K)^j
noncomputable def laneLeft (n s : ℕ) : K := (1/4 : K)+40*(s:K)/(n:K)
noncomputable def seedLeft (n s : ℕ) : K := laneLeft n s + 32/(n:K)
noncomputable def seedRight (n s : ℕ) : K := seedLeft n s + 8/(n:K)
noncomputable def tapLoss (n : ℕ) : K := 64/(n:K)^2

private theorem seedRight_eq (n s : ℕ) :
    seedRight n s = (1/4 : K) + (40*(s:K)+40)/(n:K) := by
  rw [seedRight, seedLeft, laneLeft, add_div]
  ring

variable {ι : Type*} [Fintype ι] [LinearOrder K] [IsStrictOrderedRing K]

theorem clock_count_of_geometric_hits (c : ι → K) (R : ℕ → ι → Prop) (E : Finset K)
    {T D N J : ℕ} (hD : 512 ≤ D) (hDN : D ≤ N) (hJ : 8^J ≤ D)
    {δ : K} (hδ : δ ≤ 1/(8*(D:K)))
    (initial : ∃ x, R 0 x ∧ 0 < c x)
    (left : ∀ k < T, ∀ x, R k x → 0 < c x →
      ∃ z, R (k+1) z ∧ 0 < c z ∧ c z < δ*c x)
    (scale : ∀ k < T, ∀ x, R k x → 0 < c x → ∀ j : Fin (J+1), 0 < j.val →
      ∃ y, R (k+1) y ∧
        c y ∈ Set.Ioo (scaleClock j.val*c x) (2*scaleClock j.val*c x))
    (hit : ∀ k ≤ T+D/2, ∀ x, R k x → 0 < c x →
      ∀ {L H l r : K}, Avoids E (Set.Ioo L H) → Set.Ioo l r ⊆ Set.Ioo L H →
      ((∃ s : Fin (N/64), l = seedLeft N s.val*c x ∧ r = seedRight N s.val*c x) ∨
        (l = (1-tapLoss N)*c x ∧ r = c x)) →
      ∃ z, R (k+1) z ∧ c z ∈ Set.Ioo l r) :
    (T*((J+1)*(N/64))-E.card)*(D/2+1) ≤ Fintype.card ι := by
  have dK : (512 : K) ≤ (D : K) := by exact_mod_cast hD
  have nK : (512 : K) ≤ (N : K) := dK.trans (Nat.cast_le.mpr hDN)
  have dpos : 0 < (D : K) := by linarith
  have npos : 0 < (N : K) := by linarith
  have delta : δ ≤ 1 := hδ.trans ((div_le_iff₀ (mul_pos (by norm_num) dpos)).mpr (by
    linarith only [dK]))
  let α (g : Fin (J+1)) : K := scaleClock g.val
  let Lo (g : Fin (J+1)) : K := α g / 4
  let Hi (g : Fin (J+1)) : K := if g.val = 0 then 1 else 2*α g
  have p8 (g : Fin (J+1)) : 0 < (8 : K)^g.val := pow_pos (by norm_num) _
  have apos (g : Fin (J+1)) : 0 < α g := one_div_pos.mpr (p8 g)
  have lower_scale (g : Fin (J+1)) : 1/(D:K) ≤ α g := by
    have bound : (8:K)^J ≤ (D:K) := by exact_mod_cast hJ
    exact one_div_le_one_div_of_le (p8 g)
      ((pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ g.isLt)).trans bound)
  have group (g : Fin (J+1)) : δ ≤ Lo g ∧ Hi g ≤ 1 := by
    constructor
    · calc
        δ ≤ 1/(8*(D:K)) := hδ
        _ = (1/(D:K))/8 := by rw [div_div, mul_comm (8:K)]
        _ ≤ α g/8 := div_le_div_of_nonneg_right (lower_scale g) (by norm_num)
        _ ≤ Lo g := by dsimp only [Lo]; linarith only [(apos g).le]
    · by_cases g0 : g.val = 0
      · simp only [Hi, ite_eq_left g0, le_refl]
      · have small : α g ≤ 1/8 := by
          simpa only [α, scaleClock, pow_one] using
            (one_div_pow_le_one_div_pow_of_le (a := (8:K)) (by norm_num)
              (show 1 ≤ g.val by omega))
        dsimp only [Hi]
        rw [ite_eq_right g0]
        linarith only [small]
  have group_sep (g h : Fin (J+1)) (gh : g < h) : Hi h ≤ Lo g := by
    have gh' : g.val+1 ≤ h.val := Nat.succ_le_of_lt gh
    have h0 : h.val ≠ 0 := by omega
    have small : α h ≤ (1:K)/(8:K)^(g.val+1) :=
      one_div_pow_le_one_div_pow_of_le (by norm_num) gh'
    rw [pow_succ, ← div_div] at small
    change α h ≤ α g/8 at small
    dsimp only [Hi, Lo]
    rw [ite_eq_right h0]
    linarith only [small]
  have drift : ((D/2 : ℕ):K)*tapLoss N ≤ 32/(N:K) := by
    have steps : (D/2)*2 ≤ N := (Nat.div_mul_le_self D 2).trans hDN
    have steps' : ((D/2 : ℕ):K)*2 ≤ (N:K) := by exact_mod_cast steps
    calc
      _ = ((D/2 : ℕ):K)*64/(N:K)^2 := by rw [tapLoss]; ring
      _ ≤ 32*(N:K)/(N:K)^2 := (div_le_div_iff_of_pos_right (pow_pos npos 2)).mpr
        (by linarith only [steps'])
      _ = _ := by field_simp [npos.ne']
  let l (s : Fin (N/64)) : K := laneLeft N s.val
  let a (s : Fin (N/64)) : K := seedLeft N s.val
  let b (s : Fin (N/64)) : K := seedRight N s.val
  have seed (s : Fin (N/64)) : (1/4 : K) ≤ l s ∧
      l s+((D/2 : ℕ):K)*tapLoss N ≤ a s ∧ b s ≤ 1 := by
    refine ⟨le_add_of_nonneg_right (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) npos.le),
      add_le_add_right drift _, ?_⟩
    have ticks : (s.val+1)*64 ≤ N :=
      (Nat.mul_le_mul_right 64 (Nat.succ_le_of_lt s.isLt)).trans (Nat.div_mul_le_self N 64)
    have ticks' : ((s.val:K)+1)*64 ≤ (N:K) := by exact_mod_cast ticks
    have q : (40*(s.val:K)+40)/(N:K) ≤ 5/8 :=
      (div_le_iff₀ npos).mpr (by linarith only [ticks'])
    change seedRight N s.val ≤ (1:K)
    rw [seedRight_eq]
    linarith only [q]
  have seed_sep (s t : Fin (N/64)) (st : s < t) : b s ≤ l t := by
    have st' : s.val+1 ≤ t.val := Nat.succ_le_of_lt st
    have h : (s.val:K)+1 ≤ (t.val:K) := by exact_mod_cast st'
    change seedRight N s.val ≤ laneLeft N t.val
    rw [seedRight_eq, laneLeft]
    exact add_le_add_right ((div_le_div_iff_of_pos_right npos).mpr (by linarith only [h])) _
  have center (k : ℕ) (hk : k < T) (x : ι) (hx : R k x) (xp : 0 < c x) (g : Fin (J+1)) :
      ∃ d ≤ k+1, ∃ y, R d y ∧ 0 < c y ∧
        Lo g*c x ≤ (1/4:K)*c y ∧ c y ≤ Hi g*c x := by
    by_cases g0 : g.val = 0
    · exact ⟨k, Nat.le_succ _, x, hx, xp,
        by simp only [Lo, α, scaleClock, g0, pow_zero, div_one, le_refl],
        by simp only [Hi, ite_eq_left g0, one_mul, le_refl]⟩
    · obtain ⟨y,hy,hlo,hhi⟩ := scale k hk x hx xp g (Nat.pos_of_ne_zero g0)
      refine ⟨k+1, le_rfl, y, hy, (mul_pos (apos g) xp).trans hlo, ?_, ?_⟩
      · calc
          Lo g*c x = (1/4:K)*(α g*c x) := by dsimp only [Lo]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hlo.le (by norm_num)
      · simpa only [Hi, ite_eq_right g0] using hhi.le
  exact clock_count_of_interval_hits c R E T (J+1) (N/64) (D/2)
    δ (tapLoss N) (1/4) 1 (by norm_num) le_rfl
    (div_nonneg (by norm_num) (sq_nonneg _)) delta
    Lo Hi l a b group group_sep seed seed_sep initial left
    (fun k hk x hx xp g => by simpa only [one_mul] using center k hk x hx xp g) hit

end RKResearch.Certified.FiniteLanePacking
