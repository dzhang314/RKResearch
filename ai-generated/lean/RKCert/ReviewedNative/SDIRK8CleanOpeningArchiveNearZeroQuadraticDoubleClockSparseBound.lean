module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockRadicalBound
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockHighTwoTape
import Mathlib.Tactic.Ring

@[expose] public section

/-! A coefficientwise sparse step consumes the sum of the
three argument weights. The only concrete reads here are
the small weights at sample zero, not clock atom digits. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

def QuadraticDoubleTapeBound (p : QuadraticDoubleTimeTape) (B : ℕ) : Prop :=
  ∀ j : Fin 6, (p j).weightedAbs≤B

def quadraticDoubleWeightMass (w : QuadraticDoubleTimeWeights) : ℕ :=
  w.c0.weightedAbs+w.c1.weightedAbs+w.c2.weightedAbs

private theorem double_sparse_shift_bound (w : QuadraticDoubleZ4) {p : QuadraticDoubleTimeTape}
    {B : ℕ} (h : QuadraticDoubleTapeBound p B) (k : ℕ) (j : Fin 6) :
    (if k≤j.val then w.mul (p ⟨j.val-k,(Nat.sub_le _ _).trans_lt j.isLt⟩)
      else QuadraticDoubleZ4.ofInt 0).weightedAbs≤w.weightedAbs*B := by
  by_cases hj : k≤j.val
  · rw [if_pos hj]
    have b := h ⟨j.val-k,(Nat.sub_le _ _).trans_lt j.isLt⟩
    exact (QuadraticDoubleZ4.weightedAbs_mul _ _).trans (Nat.mul_le_mul_left w.weightedAbs b)
  · rw [if_neg hj,QuadraticDoubleZ4.weightedAbs_ofInt,Int.natAbs_zero]
    exact Nat.zero_le _

theorem quadratic_double_tape_sparse_mul_bound (w : QuadraticDoubleTimeWeights)
    {p : QuadraticDoubleTimeTape} {B : ℕ} (h : QuadraticDoubleTapeBound p B) :
    QuadraticDoubleTapeBound (quadraticDoubleTapeSparseMul w p) (quadraticDoubleWeightMass w*B) := by
  intro j
  let u := w.c0.mul (p j)
  let v := if 1≤j.val then w.c1.mul (p ⟨j.val-1,(Nat.sub_le _ _).trans_lt j.isLt⟩)
    else QuadraticDoubleZ4.ofInt 0
  let s := if 2≤j.val then w.c2.mul (p ⟨j.val-2,(Nat.sub_le _ _).trans_lt j.isLt⟩)
    else QuadraticDoubleZ4.ofInt 0
  have bu : u.weightedAbs≤w.c0.weightedAbs*B :=
    (QuadraticDoubleZ4.weightedAbs_mul _ _).trans (Nat.mul_le_mul_left _ (h j))
  have bv : v.weightedAbs≤w.c1.weightedAbs*B := double_sparse_shift_bound w.c1 h 1 j
  have bs : s.weightedAbs≤w.c2.weightedAbs*B := double_sparse_shift_bound w.c2 h 2 j
  change ((u.add v).add s).weightedAbs≤quadraticDoubleWeightMass w*B
  calc
    _≤u.weightedAbs+v.weightedAbs+s.weightedAbs :=
      (QuadraticDoubleZ4.weightedAbs_add _ _).trans
        (Nat.add_le_add_right (QuadraticDoubleZ4.weightedAbs_add u v) s.weightedAbs)
    _≤w.c0.weightedAbs*B+w.c1.weightedAbs*B+w.c2.weightedAbs*B :=
      Nat.add_le_add (Nat.add_le_add bu bv) bs
    _=_ := by
      unfold quadraticDoubleWeightMass
      ring

theorem quadratic_double_zero_weight_mass :
    quadraticDoubleWeightMass (quadraticDoubleLiteralXWeights 0)=68 ∧
    quadraticDoubleWeightMass (quadraticDoubleLiteralYWeights 0)=186 :=
  ⟨by decide,by decide⟩

theorem quadratic_double_zero_sparse_bounds {p : QuadraticDoubleTimeTape} {B : ℕ}
    (h : QuadraticDoubleTapeBound p B) :
    QuadraticDoubleTapeBound (quadraticDoubleTapeSparseMul (quadraticDoubleLiteralXWeights 0) p) (2^8*B) ∧
    QuadraticDoubleTapeBound (quadraticDoubleTapeSparseMul (quadraticDoubleLiteralYWeights 0) p) (2^8*B) := by
  obtain ⟨hx,hy⟩ := quadratic_double_zero_weight_mass
  have bx : quadraticDoubleWeightMass (quadraticDoubleLiteralXWeights 0)≤(2:ℕ)^8 := by
    rw [hx]
    decide
  have byy : quadraticDoubleWeightMass (quadraticDoubleLiteralYWeights 0)≤(2:ℕ)^8 := by
    rw [hy]
    decide
  exact
    ⟨fun j => ((quadratic_double_tape_sparse_mul_bound (quadraticDoubleLiteralXWeights 0) h) j).trans
        (Nat.mul_le_mul_right B bx),
      fun j => ((quadratic_double_tape_sparse_mul_bound (quadraticDoubleLiteralYWeights 0) h) j).trans
        (Nat.mul_le_mul_right B byy)⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
