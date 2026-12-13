module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockPrefixGuards
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockHighSixteenBound
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockTerminalRail
import Mathlib.Tactic.NormNum

@[expose] public section

/-! Bound the full signed r rail by the checked countdown
and original low-input guards. Apart from small budget
arithmetic, the only closed value tested here is the
unchanged reference digit; no Horner tape is evaluated. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open RegularClock
open IntegerPolyRootReplay (ZP)

private theorem double_prefix_checked_shape :
    quadraticDoublePrefixShape 18 (SymmetricSource.coefficients.take 16) := by
  change (19:ℕ)≤19 ∧ (18:ℕ)≤18 ∧ (17:ℕ)≤17 ∧ (16:ℕ)≤16 ∧
    (15:ℕ)≤15 ∧ (14:ℕ)≤14 ∧ (13:ℕ)≤13 ∧ (12:ℕ)≤12 ∧
    (11:ℕ)≤11 ∧ (10:ℕ)≤10 ∧ (9:ℕ)≤9 ∧ (8:ℕ)≤8 ∧
    (7:ℕ)≤7 ∧ (6:ℕ)≤6 ∧ (5:ℕ)≤5 ∧ (4:ℕ)≤4 ∧ True
  simp only [le_refl,and_self]

theorem quadratic_double_terminal_zero_weighted_bound :
    QuadraticDoubleTapeBound (quadraticDoubleLiteralTerminalTape 0)
      (190*((2:ℕ)^77*((2:ℕ)^8)^18)) := by
  let D : ℕ := (2:ℕ)^77
  let T : ℕ := (2:ℕ)^8
  let rows := SymmetricSource.coefficients.take 16
  obtain ⟨xw,yw⟩ := quadratic_double_zero_weight_mass
  have live : 2≤T := by norm_num [T]
  have hx : quadraticDoubleWeightMass (quadraticDoubleLiteralXWeights 0)≤T := by
    rw [xw]
    norm_num [T]
  have hy : quadraticDoubleWeightMass (quadraticDoubleLiteralYWeights 0)≤T := by
    rw [yw]
    norm_num [T]
  have k : (18:ℕ)-rows.length=2 := rfl
  have count : quadraticDoubleAtomCount rows+6=190 := rfl
  have ht : QuadraticDoubleTapeBound (quadraticDoubleLiteralHigh16Tape 0)
      (6*(D*T^(18-rows.length))) := by
    rw [k]
    exact quadratic_double_literal_high16_weighted_bound
  have ha (r : List ZP) (hr : r ∈ rows) (p : ZP) (hp : p ∈ r) :
      QuadraticDoubleTapeBound (quadraticDoubleTapeAtom p) D :=
    quadratic_double_deck_slots_atom_bound quadratic_double_literal_prefix_slots_guard r hr p hp
  have h := quadratic_double_tape_continue_count_bound (quadraticDoubleLiteralXWeights 0)
    (quadraticDoubleLiteralYWeights 0) (D:=D) (T:=T) (N:=6) live hx hy 18 rows
    double_prefix_checked_shape ha (quadraticDoubleLiteralHigh16Tape 0) ht
  rw [count] at h
  exact h

private theorem double_real_rail_sum_bound (v : List ℕ) (B : ℕ)
    (h : ∀ x ∈ v,x≤B) : v.sum≤v.length*B := by
  induction v with
  | nil => simp only [List.sum_nil,List.length_nil,zero_mul,le_refl]
  | cons x v ih =>
    have t := ih (fun z hz => h z (List.mem_cons_of_mem x hz))
    rw [List.sum_cons]
    calc
      _≤B+v.length*B := Nat.add_le_add (h x (by simp)) t
      _=_ := by
        simp only [List.length_cons,Nat.succ_eq_add_one,Nat.add_mul,one_mul,Nat.add_comm]

private theorem double_real_rail_norm_bound (p : QuadraticDoubleTimeTape) (B : ℕ)
    (h : QuadraticDoubleTapeBound p B) :
    IntegerPolyRootReplay.Packing.norm (List.ofFn (fun j : Fin 6 => (p j).r))≤6*B := by
  let v := (List.ofFn (fun j : Fin 6 => (p j).r)).map Int.natAbs
  have w : ∀ x ∈ v,x≤B := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
    exact (QuadraticDoubleZ4.weightedAbs_real_le (p j)).trans (h j)
  have length : v.length=6 := by
    simp only [v,List.length_map,List.length_ofFn]
  have s := double_real_rail_sum_bound v B w
  rw [length] at s
  exact s

private theorem double_literal_reference_r_norm :
    IntegerPolyRootReplay.Packing.norm quadraticDoubleTerminalRefZeroR≤(2:ℕ)^56 := by decide

theorem quadratic_double_terminal_zero_r_norm_lt_pow :
    IntegerPolyRootReplay.Packing.norm quadraticDoubleTerminalZeroR+
      IntegerPolyRootReplay.Packing.norm quadraticDoubleTerminalRefZeroR<(2:ℕ)^233 := by
  have h : IntegerPolyRootReplay.Packing.norm quadraticDoubleTerminalZeroR≤
      6*(190*((2:ℕ)^77*((2:ℕ)^8)^18)) :=
    double_real_rail_norm_bound (quadraticDoubleLiteralTerminalTape 0) _
      quadratic_double_terminal_zero_weighted_bound
  have k : 6*(190*((2:ℕ)^77*((2:ℕ)^8)^18))+(2:ℕ)^56<(2:ℕ)^233 := by norm_num
  exact (Nat.add_le_add h double_literal_reference_r_norm).trans_lt k

theorem quadratic_double_terminal_zero_r_radix_small :
    IntegerPolyRootReplay.Packing.norm quadraticDoubleTerminalZeroR+
      IntegerPolyRootReplay.Packing.norm quadraticDoubleTerminalRefZeroR<(23:ℕ)^52 :=
  quadratic_double_terminal_zero_r_norm_lt_pow.trans (by norm_num)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
