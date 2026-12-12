module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2H2Link
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2ProjectedWScalarCarry
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2ProjectedWScalarCarry
import RKCert.ReviewedNative.IntegerChunkedBezout
import Mathlib.Tactic.Ring

@[expose] public section

/-! The complement and the four lip coordinates come from their
canonical already proved coefficient reads. Stop every carry at a
small-degree checkpoint. There is no duplicate H₂ list. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Pivot
open ArchiveQ0.ExteriorPencil.NormalizedColumns
open VerticalCenter2Model NormalizedTable
open IntegerPolyRootReplay IntegerPolyRootReplay.QuadraticAffine IntegerPolyRootReplay.Packing

private def hTail (i : ℕ) : ZP := orientedH2.drop (8*i)
private def hBlock (i : ℕ) : ZP := (hTail i).take 8

private def shortCandidate (p : ZP) : ZP :=
  (((IntegerPolyRootReplay.reduce [551,229,35,1] 3 (p.length-3) p).take 3).map (fun n=>n%1031))

private def withShortTail (i : ℕ) (p : ZP) : ZP :=
  IntegerPolyRootReplay.add (hBlock i) (IntegerPolyRootReplay.shift p 8)

private def h₄ : ZP := shortCandidate (hTail 4)
private def h₃ : ZP := shortCandidate (withShortTail 3 h₄)
private def h₂ : ZP := shortCandidate (withShortTail 2 h₃)
private def h₁ : ZP := [1021,712,534]
private def h₀ : ZP := [734,780,874]

private theorem read_h₄_check : checkLiteralClockCarry (.atom (hTail 4)) 8 h₄=true := by decide
private theorem read_h₃_check : checkLiteralClockCarry (.atom (withShortTail 3 h₄)) 8 h₃=true := by decide
private theorem read_h₂_check : checkLiteralClockCarry (.atom (withShortTail 2 h₃)) 8 h₂=true := by decide
private theorem read_h₁_check : checkLiteralClockCarry (.atom (withShortTail 1 h₂)) 8 h₁=true := by decide
private theorem read_h₀_check : checkLiteralClockCarry (.atom (withShortTail 0 h₁)) 8 h₀=true := by decide

private theorem coefficient_a₀_check :
    checkLiteralClockCarry (.atom (candidateCoeffs 0 0)) 8 [81,894,637]=true := by decide
private theorem coefficient_b₀_check :
    checkLiteralClockCarry (.atom (candidateCoeffs 0 1)) 8 [529,852,556]=true := by decide
private theorem coefficient_a₁_check :
    checkLiteralClockCarry (.atom (candidateCoeffs 1 0)) 8 [717,96,753]=true := by decide
private theorem coefficient_b₁_check :
    checkLiteralClockCarry (.atom (candidateCoeffs 1 1)) 8 [121,280,737]=true := by decide

variable {R : Type*} [CommRing R]

private theorem h_tail_eval_step (x : R) (i : ℕ) (hi : i<4) :
    IntegerPolyRootReplay.eval (hTail i) x=
      IntegerPolyRootReplay.eval (hBlock i) x+x^8*IntegerPolyRootReplay.eval (hTail (i+1)) x := by
  have len : orientedH2.length=40 := by decide
  have short : (hBlock i).length=8 := by
    simp only [hBlock,hTail,List.length_take,List.length_drop,len]
    exact min_eq_left (by omega)
  have next : (hTail i).drop 8=hTail (i+1) := by
    simp only [hTail,List.drop_drop,Nat.mul_succ]
  have h:=Chunked.eval_append (hBlock i) ((hTail i).drop 8) x
  change IntegerPolyRootReplay.eval ((hTail i).take 8++(hTail i).drop 8) x=_ at h
  rwa [List.take_append_drop,short,next] at h

private theorem h_tail_read_step (f : PointField→+*R) (x : R) (root : centerTwoCubic (559:R) x=0)
    (i : ℕ) (hi : i<4) (p q : ZP)
    (read : IntegerPolyRootReplay.eval (hTail (i+1)) x=IntegerPolyRootReplay.eval p x)
    (check : checkLiteralClockCarry (.atom (withShortTail i p)) 8 q=true) :
    IntegerPolyRootReplay.eval (hTail i) x=IntegerPolyRootReplay.eval q x := by
  have h:=read_checked_literal_clock f x root check
  change IntegerPolyRootReplay.eval (withShortTail i p) x=IntegerPolyRootReplay.eval q x at h
  rw [withShortTail,eval_add,eval_shift] at h
  rwa [h_tail_eval_step x i hi,read]

theorem literal_h2_short_read (f : PointField→+*R) (x : R) (root : centerTwoCubic (559:R) x=0) :
    semRead (f.comp orientedBase) x actualH2=IntegerPolyRootReplay.eval [734,780,874] x := by
  have h4 : IntegerPolyRootReplay.eval (hTail 4) x=IntegerPolyRootReplay.eval h₄ x :=
    read_checked_literal_clock f x root read_h₄_check
  have h3 := h_tail_read_step f x root 3 (by decide) h₄ h₃ h4 read_h₃_check
  have h2 := h_tail_read_step f x root 2 (by decide) h₃ h₂ h3 read_h₂_check
  have h1 := h_tail_read_step f x root 1 (by decide) h₂ h₁ h2 read_h₁_check
  have h0 := h_tail_read_step f x root 0 (by decide) h₁ h₀ h1 read_h₀_check
  change IntegerPolyRootReplay.eval orientedH2 x=IntegerPolyRootReplay.eval [734,780,874] x at h0
  calc
    _=IntegerPolyRootReplay.eval orientedH2 x := by
      simp only [semRead,RingHom.comp_apply,oriented_base_sqrt,map_ofNat,orientedH2,
        eval_add,eval_scale,Int.cast_ofNat]
    _=_ := h0

theorem literal_ab_columns_short_read (f : PointField→+*R) (x : R)
    (root : centerTwoCubic (559:R) x=0) :
    let c:=normalized x (559:R) (2:R)
    (c 0).a=IntegerPolyRootReplay.eval [81,894,637] x ∧
    (c 0).b=IntegerPolyRootReplay.eval [529,852,556] x ∧
    (c 1).a=IntegerPolyRootReplay.eval [717,96,753] x ∧
    (c 1).b=IntegerPolyRootReplay.eval [121,280,737] x :=
  ⟨(normalized_entry_read f x 0 0).trans (read_checked_literal_clock f x root coefficient_a₀_check),
    (normalized_entry_read f x 0 1).trans (read_checked_literal_clock f x root coefficient_b₀_check),
    (normalized_entry_read f x 1 0).trans (read_checked_literal_clock f x root coefficient_a₁_check),
    (normalized_entry_read f x 1 1).trans (read_checked_literal_clock f x root coefficient_b₁_check)⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Pivot
