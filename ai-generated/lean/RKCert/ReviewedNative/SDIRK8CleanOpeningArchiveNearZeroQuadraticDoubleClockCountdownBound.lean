module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockBandFold
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockSparseBound
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

@[expose] public section

/-! A factored analytic budget for the original Horner countdown.
Every appended atom contributes one budget unit; a sparse edge
spends one power of T. This file uses no literal table permission. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (ZP)

private theorem double_count_scaled_atom (n : ℕ) (p : ZP) {D T : ℕ}
    (live : 2≤T) (h : QuadraticDoubleTapeBound (quadraticDoubleTapeAtom p) D) :
    QuadraticDoubleTapeBound (quadraticDoubleTapeScale ((2:ℤ)^n) (quadraticDoubleTapeAtom p)) (D*T^n) := by
  intro j
  change ((quadraticDoubleTapeAtom p j).scale ((2:ℤ)^n)).weightedAbs≤D*T^n
  rw [QuadraticDoubleZ4.weightedAbs_scale,Int.natAbs_pow]
  change (2:ℕ)^n*(quadraticDoubleTapeAtom p j).weightedAbs≤D*T^n
  calc
    _≤T^n*D := Nat.mul_le_mul (Nat.pow_le_pow_left live n) (h j)
    _=_ := Nat.mul_comm _ _

private theorem double_count_sparse_edge (w : QuadraticDoubleTimeWeights)
    {T D n L N : ℕ} {a p : QuadraticDoubleTimeTape}
    (hw : quadraticDoubleWeightMass w≤T)
    (ha : QuadraticDoubleTapeBound a (L*(D*T^(n+1))))
    (hp : QuadraticDoubleTapeBound p (N*(D*T^n))) :
    QuadraticDoubleTapeBound (quadraticDoubleTapeAdd a (quadraticDoubleTapeSparseMul w p))
      ((L+N)*(D*T^(n+1))) := by
  intro j
  have hs := (quadratic_double_tape_sparse_mul_bound w hp) j
  calc
    _≤(a j).weightedAbs+(quadraticDoubleTapeSparseMul w p j).weightedAbs :=
      QuadraticDoubleZ4.weightedAbs_add _ _
    _≤L*(D*T^(n+1))+T*(N*(D*T^n)) :=
      Nat.add_le_add (ha j) (hs.trans (Nat.mul_le_mul_right _ hw))
    _=_ := by
      simp only [pow_succ]
      ring

/-- The original inner row never spends a power past countdown
zero: after the last atom there is no multiplication by a tail. -/
theorem quadratic_double_tape_row_count_bound (w : QuadraticDoubleTimeWeights)
    {T D : ℕ} (live : 2≤T) (hw : quadraticDoubleWeightMass w≤T)
    (n : ℕ) (p : List ZP) (short : p.length≤n+1)
    (atoms : ∀ a ∈ p, QuadraticDoubleTapeBound (quadraticDoubleTapeAtom a) D) :
    QuadraticDoubleTapeBound (quadraticDoubleTapeRow w n p) (p.length*(D*T^n)) := by
  induction p generalizing n with
  | nil =>
    simp only [quadraticDoubleTapeRow,List.length_nil,zero_mul]
    intro j
    simp only [quadraticDoubleTapeZero,QuadraticDoubleZ4.weightedAbs_ofInt,Int.natAbs_zero,le_refl]
  | cons a p ih =>
    have ha : QuadraticDoubleTapeBound (quadraticDoubleTapeAtom a) D := atoms a (by simp)
    have tail : ∀ b ∈ p, QuadraticDoubleTapeBound (quadraticDoubleTapeAtom b) D :=
      fun b hb => atoms b (List.mem_cons_of_mem a hb)
    cases p with
    | nil =>
      simpa only [quadraticDoubleTapeRow,List.length_cons,List.length_nil,zero_add,one_mul] using
        double_count_scaled_atom n a live ha
    | cons b p =>
      cases n with
      | zero =>
        simp only [List.length_cons] at short
        omega
      | succ n =>
        have room : (b::p).length≤n+1 := by
          simp only [List.length_cons] at short ⊢
          omega
        have hhead : QuadraticDoubleTapeBound
            (quadraticDoubleTapeScale ((2:ℤ)^(n+1)) (quadraticDoubleTapeAtom a)) (1*(D*T^(n+1))) := by
          simpa only [one_mul] using double_count_scaled_atom (n+1) a live ha
        have htail := ih n room tail
        have h := double_count_sparse_edge w (T:=T) (D:=D) (n:=n) (L:=1) (N:=(b::p).length) hw hhead htail
        change QuadraticDoubleTapeBound
          (quadraticDoubleTapeAdd
            (quadraticDoubleTapeScale ((2:ℤ)^(n+1)) (quadraticDoubleTapeAtom a))
            (quadraticDoubleTapeSparseMul w (quadraticDoubleTapeRow w ((n+1)-1) (b::p))))
          (((b::p).length+1)*(D*T^(n+1)))
        rw [Nat.add_sub_cancel]
        simpa only [Nat.add_comm 1] using h

def quadraticDoublePrefixShape : ℕ → List (List ZP) → Prop
  | _,[] => True
  | 0,_::_ => False
  | n+1,r::rs => r.length≤n+2 ∧ quadraticDoublePrefixShape n rs

def quadraticDoubleAtomCount : List (List ZP) → ℕ
  | [] => 0
  | r::rs => r.length+quadraticDoubleAtomCount rs

/-- A nonempty outer continuation needs one unused countdown
power. Its supplied tail is charged at the exact remaining
countdown, before any later argument weight is applied. -/
theorem quadratic_double_tape_continue_count_bound (w x : QuadraticDoubleTimeWeights)
    {T D N : ℕ} (live : 2≤T) (hw : quadraticDoubleWeightMass w≤T) (hx : quadraticDoubleWeightMass x≤T)
    (n : ℕ) (rows : List (List ZP)) (shape : quadraticDoublePrefixShape n rows)
    (atoms : ∀ r ∈ rows, ∀ a ∈ r, QuadraticDoubleTapeBound (quadraticDoubleTapeAtom a) D)
    (tail : QuadraticDoubleTimeTape)
    (fit : QuadraticDoubleTapeBound tail (N*(D*T^(n-rows.length)))) :
    QuadraticDoubleTapeBound (quadraticDoubleTapeContinue w x n rows tail)
      ((quadraticDoubleAtomCount rows+N)*(D*T^n)) := by
  induction rows generalizing n with
  | nil =>
    simpa only [quadraticDoubleTapeContinue,quadraticDoubleAtomCount,List.length_nil,Nat.sub_zero,zero_add] using fit
  | cons r rs ih =>
    cases n with
    | zero => exact False.elim shape
    | succ n =>
      have hs : r.length≤n+2 ∧ quadraticDoublePrefixShape n rs := shape
      have hsub : (n+1)-(r::rs).length=n-rs.length := by
        simp only [List.length_cons]
        omega
      change QuadraticDoubleTapeBound tail (N*(D*T^((n+1)-(r::rs).length))) at fit
      rw [hsub] at fit
      have hr := quadratic_double_tape_row_count_bound w live hw (n+1) r hs.1 (atoms r (by simp))
      have ha : ∀ b ∈ rs, ∀ a ∈ b, QuadraticDoubleTapeBound (quadraticDoubleTapeAtom a) D :=
        fun b hb => atoms b (List.mem_cons_of_mem r hb)
      have ht := ih n hs.2 ha fit
      have h := double_count_sparse_edge x (T:=T) (D:=D) (n:=n) (L:=r.length)
        (N:=quadraticDoubleAtomCount rs+N) hx hr ht
      change QuadraticDoubleTapeBound
        (quadraticDoubleTapeAdd (quadraticDoubleTapeRow w (n+1) r)
          (quadraticDoubleTapeSparseMul x (quadraticDoubleTapeContinue w x ((n+1)-1) rs tail)))
        ((r.length+quadraticDoubleAtomCount rs+N)*(D*T^(n+1)))
      rw [Nat.add_sub_cancel]
      simpa only [Nat.add_assoc] using h

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
