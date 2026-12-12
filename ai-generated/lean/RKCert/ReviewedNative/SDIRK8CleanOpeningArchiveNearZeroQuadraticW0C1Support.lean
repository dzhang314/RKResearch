module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticR0JPacket
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0TapeInput
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Structural support of the exact signed J packet. This
bounds the actual reflected integer lists, with no coefficient
calculation and no assumption that a top coefficient cancels. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (ZP shift)
open IntegerPolyRootReplay.Packing (Expr data)

private theorem c1_add_length (p q : ZP) :
    (IntegerPolyRootReplay.add p q).length=max p.length q.length := by
  induction p generalizing q with
  | nil => simp [IntegerPolyRootReplay.add]
  | cons a p ih =>
    cases q with
    | nil => simp [IntegerPolyRootReplay.add]
    | cons b q =>
      simp only [IntegerPolyRootReplay.add,List.length_cons,ih,Nat.succ_max_succ]

/-- The asymmetric bound accounts for the zero padding when
the second input tape is empty. -/
private theorem c1_mul_length (p q : ZP) :
    (IntegerPolyRootReplay.mul p q).length≤p.length+(q.length-1) := by
  induction p with
  | nil => simp [IntegerPolyRootReplay.mul]
  | cons a p ih =>
    rw [IntegerPolyRootReplay.mul,c1_add_length]
    simp only [IntegerPolyRootReplay.scale,List.length_map,List.length_cons]
    exact max_le (by omega) (by omega)

def quadraticC1ExprWidth : Expr→ℕ
  | .atom p => p.length
  | .plus p q | .minus p q => max (quadraticC1ExprWidth p) (quadraticC1ExprWidth q)
  | .times p q => quadraticC1ExprWidth p+(quadraticC1ExprWidth q-1)
  | .coeff _ p => quadraticC1ExprWidth p

theorem quadratic_c1_expr_data_width (e : Expr) :
    (data e).length≤quadraticC1ExprWidth e := by
  induction e with
  | atom p => exact le_rfl
  | plus p q hp hq =>
    simp only [data,quadraticC1ExprWidth,c1_add_length]
    exact max_le_max hp hq
  | minus p q hp hq =>
    simp only [data,quadraticC1ExprWidth,IntegerPolyRootReplay.sub,c1_add_length,
      IntegerPolyRootReplay.scale,List.length_map]
    exact max_le_max hp hq
  | times p q hp hq =>
    exact (c1_mul_length (data p) (data q)).trans (Nat.add_le_add hp (Nat.sub_le_sub_right hq 1))
  | coeff c p hp =>
    simpa only [data,quadraticC1ExprWidth,IntegerPolyRootReplay.scale,List.length_map] using hp

private theorem c1_shift_length (p : ZP) (n : ℕ) : (shift p n).length=p.length+n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [shift,List.length_cons,ih]
    omega

private theorem c1_pair_shift_le_four (i : Fin 6) : quadraticC2Shift i≤4 := by
  fin_cases i <;> decide

private theorem c1_j_width (d : ℤ) (p : QuadraticTimeTapes) (hp : ∀ j : Fin 4,(p j).length≤19)
    (i : Fin 6) (j : Fin 4) :
    quadraticC1ExprWidth (quadraticC1JExpr d p i j)≤19 := by
  simp only [quadraticC1JExpr,quadraticC1ExprWidth]
  refine max_le ?_ (hp j)
  split <;> simp

private theorem c1_omega_width (q : Fin 4→Expr) (n : ℕ)
    (hq : ∀ j : Fin 4,quadraticC1ExprWidth (q j)≤n) (j : Fin 4) :
    quadraticC1ExprWidth (quadraticC2OmegaExpr q j)≤n := by
  fin_cases j
  · exact max_le (hq 1) (hq 3)
  · exact max_le (hq 0) (hq 2)
  · exact max_le (hq 1) (hq 3)
  · exact max_le (hq 0) (hq 2)

private theorem c1_sum_width (p : Fin 6→Expr) (n : ℕ)
    (hp : ∀ i : Fin 6,quadraticC1ExprWidth (p i)≤n) :
    quadraticC1ExprWidth (quadraticC2ExprSum p)≤n :=
  max_le (max_le (max_le (max_le (max_le (hp 0) (hp 1)) (hp 2)) (hp 3)) (hp 4)) (hp 5)

theorem quadratic_c1_full_data_length (d : ℤ) (p : QuadraticTimeTapes)
    (w : Fin 6→Fin 2→ZP) (n : ℕ) (hp : ∀ j : Fin 4,(p j).length≤19)
    (hw : ∀ (i : Fin 6) (k : Fin 2),(w i k).length≤n) (j : Fin 4) :
    (data (quadraticC1FullExpr d p w j)).length≤n+22 := by
  apply (quadratic_c1_expr_data_width _).trans
  unfold quadraticC1FullExpr
  apply c1_sum_width
  intro i
  let q:=quadraticC1JExpr d p i
  have hq : ∀ l : Fin 4,quadraticC1ExprWidth (q l)≤19 := c1_j_width d p hp i
  have hs : (shift [1] (quadraticC2Shift i)).length≤5 := by
    rw [c1_shift_length]
    have h := c1_pair_shift_le_four i
    simp only [List.length_cons,List.length_nil]
    omega
  let inner := max ((w i 0).length+(quadraticC1ExprWidth (q j)-1))
    ((w i 1).length+(quadraticC1ExprWidth (quadraticC2OmegaExpr q j)-1))
  have hi : inner≤n+18 := max_le
    (Nat.add_le_add (hw i 0) (Nat.sub_le_sub_right (hq j) 1))
    (Nat.add_le_add (hw i 1) (Nat.sub_le_sub_right (c1_omega_width q 19 hq j) 1))
  change (shift [1] (quadraticC2Shift i)).length+(inner-1)≤n+22
  have h := Nat.add_le_add hs (Nat.sub_le_sub_right hi 1)
  omega

theorem quadratic_w0_P1_tape_length (j : Fin 4) : (quadraticW0Tape j).length=19 := by
  simp [quadraticW0Tape]

theorem quadratic_w0_c1_data_length (w : Fin 6→Fin 2→ZP) (n : ℕ)
    (hw : ∀ (i : Fin 6) (k : Fin 2),(w i k).length≤n) (j : Fin 4) :
    (data (quadraticC1FullExpr (quadraticW0Den:ℤ) quadraticW0Tape w j)).length≤n+22 :=
  quadratic_c1_full_data_length _ _ w n (fun i=>le_of_eq (quadratic_w0_P1_tape_length i)) hw j

theorem quadratic_w0_c1_no_time_carry (w : Fin 6→Fin 2→ZP)
    (hw : ∀ (i : Fin 6) (k : Fin 2),(w i k).length≤7)
    (j : Fin 4) (k : ℕ) (hk : 33≤k) :
    (data (quadraticC1FullExpr (quadraticW0Den:ℤ) quadraticW0Tape w j))[k]?=none := by
  apply List.getElem?_eq_none_iff.mpr
  have h := quadratic_w0_c1_data_length w 7 hw j
  omega

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
