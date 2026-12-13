module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockPackedBlock
import Mathlib.Tactic.Ring

@[expose] public section

/-! One local certificate per small slice of the original
scaled row. Its cells store only an atom congruence and an
affine carry. There is no alternative clock evaluator here. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (ZP)

structure QuadraticDoublePackedRowCell where
  atom : ℤ
  carry : ℤ
  out : ℤ

def quadraticDoublePackedRowHead (h : ℤ) : List QuadraticDoublePackedRowCell → ℤ
  | [] => h
  | s::_ => s.out

/-- A cell covers exactly one original atom. The empty constructor
checks that the two lists end together. Any incoming tail h can be
used, so a long row can be assembled from short disjoint chunks. -/
inductive QuadraticDoublePackedRowChunkFit (x h : ℤ) :
    ℕ → List ZP → List QuadraticDoublePackedRowCell → Prop
  | nil (n : ℕ) : QuadraticDoublePackedRowChunkFit x h n [] []
  | cons {n : ℕ} {p : ZP} {ps : List ZP}
      {c : QuadraticDoublePackedRowCell} {cs : List QuadraticDoublePackedRowCell}
      (atom : IntegerPolyRootReplay.eval (p.take 6) (quadraticDoublePackedRadix:ℤ)-c.atom=
        (quadraticDoublePackedRadix:ℤ)^6*c.carry)
      (hop : ((2:ℤ)^n*c.atom+x*quadraticDoublePackedRowHead h cs)%(quadraticDoublePackedModulus:ℤ)=c.out)
      (next : QuadraticDoublePackedRowChunkFit x h (n-1) ps cs) :
      QuadraticDoublePackedRowChunkFit x h n (p::ps) (c::cs)

theorem quadratic_double_packed_row_chunk_read (x h : ℤ) {n : ℕ} {p : List ZP}
    {cells : List QuadraticDoublePackedRowCell} (f : QuadraticDoublePackedRowChunkFit x h n p cells) :
    quadraticDoubleScaledRow quadraticDoublePackedTime (x:QuadraticDoublePackedRing) n p+
        (x:QuadraticDoublePackedRing)^p.length*(h:QuadraticDoublePackedRing)=
      (quadraticDoublePackedRowHead h cells:QuadraticDoublePackedRing) := by
  induction f with
  | nil n =>
    simp only [quadraticDoubleScaledRow,List.length_nil,pow_zero,one_mul,zero_add,quadraticDoublePackedRowHead]
  | @cons n p ps c cs ha hh next ih =>
    have qa := quadratic_double_packed_atom_of_carry p c.atom c.carry ha
    have qh := quadratic_double_zmod_inner_step quadraticDoublePackedModulus n c.atom x
      (quadraticDoublePackedRowHead h cs) c.out hh
    calc
      _=(2:QuadraticDoublePackedRing)^n*IntegerPolyRootReplay.eval (p.take 6) quadraticDoublePackedTime+
          (x:QuadraticDoublePackedRing)*
            (quadraticDoubleScaledRow quadraticDoublePackedTime (x:QuadraticDoublePackedRing) (n-1) ps+
              (x:QuadraticDoublePackedRing)^ps.length*(h:QuadraticDoublePackedRing)) := by
        simp only [quadraticDoubleScaledRow,List.length_cons,pow_succ]
        ring
      _=(2:QuadraticDoublePackedRing)^n*(c.atom:QuadraticDoublePackedRing)+
          (x:QuadraticDoublePackedRing)*(quadraticDoublePackedRowHead h cs:QuadraticDoublePackedRing) := by
        rw [qa,ih]
      _=_ := qh

theorem quadratic_double_packed_full_row_read (x : ℤ) {n : ℕ} {p : List ZP}
    {cells : List QuadraticDoublePackedRowCell} (f : QuadraticDoublePackedRowChunkFit x 0 n p cells) :
    quadraticDoubleScaledRow quadraticDoublePackedTime (x:QuadraticDoublePackedRing) n p=
      (quadraticDoublePackedRowHead 0 cells:QuadraticDoublePackedRing) := by
  simpa only [Int.cast_zero,mul_zero,add_zero] using quadratic_double_packed_row_chunk_read x 0 f

theorem quadratic_double_packed_outer_step (y row tail out : ℤ)
    (e : (row+y*tail)%(quadraticDoublePackedModulus:ℤ)=out) :
    (row:QuadraticDoublePackedRing)+(y:QuadraticDoublePackedRing)*(tail:QuadraticDoublePackedRing)=
      (out:QuadraticDoublePackedRing) := by
  have w := quadratic_double_zmod_of_remainder quadraticDoublePackedModulus (row+y*tail) out e
  simpa only [Int.cast_add,Int.cast_mul] using w

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
