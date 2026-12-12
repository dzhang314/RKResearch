module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2TerminalBareWord
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveQ0Factor
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! All three literal terminal brackets are the same five-mark
read. The proof uses the factorial step only for terminal indices
0 through 4, rather than equality of any recorded finite values. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Suffix
open SmallProjectiveCubicCut ArchiveQ0 IntegralWord

variable {R : Type*} [CommRing R]

private def massZero (j : ℕ) : R := (mass (j+1):R)
private def massOne (j : ℕ) : R := (mass (j+2):R)

private theorem read_step_marked (g : R) (w : List (Pair R)) (f : ℕ→R) (j : ℕ) :
    readTerminal g (w.map some) (fun k=>((k+1:ℕ):R)*f (k+1)) j=
      ((j+1:ℕ):R)*readTerminal g (w.map some) f (j+1) := by
  induction w generalizing j with
  | nil=>rfl
  | cons a w ih=>
    simp only [List.map_cons,readTerminal,ih]
    ring

private theorem read_sub_terminal (g : R) (w : List (Option (Pair R))) (f h : ℕ→R) (j : ℕ) :
    readTerminal g w (fun k=>f k-h k) j=readTerminal g w f j-readTerminal g w h j := by
  induction w generalizing j with
  | nil=>rfl
  | cons a w ih=>
    cases a <;> simp only [readTerminal,ih] <;> ring

private theorem prepend_four (g : R) (q a b c d : Pair R) :
    let w:=[some a,some b,some c,some d]
    (q.z-q.x)*readTerminal g w massZero 0-q.z*readTerminal g w massOne 0=
      readTerminal g (some q::w) massZero 0 := by
  let w:=[some a,some b,some c,some d]
  have m : readTerminal g w (fun j=>((j+1:ℕ):R)*massZero (j+1)) 0=
      readTerminal g w (fun j=>massZero j-massOne j) 0 := by
    apply read_congr
    intro j hj
    have hs : j≤4 := hj
    have b : j+1≤7 := Nat.le_trans (Nat.succ_le_succ hs) (by decide : 5≤7)
    have e:=congrArg (fun n : ℕ=>(n:R)) (mass_step (j:=j+1) b)
    rw [Nat.cast_mul] at e
    change (mass (j+1):R)=((j+2:ℕ):R)*(mass (j+2):R) at e
    change ((j+1:ℕ):R)*(mass (j+2):R)=(mass (j+1):R)-(mass (j+2):R)
    rw [e]
    simp only [Nat.cast_add,Nat.cast_one, Nat.cast_ofNat]
    ring
  have s:=read_step_marked g [a,b,c,d] massZero 0
  change readTerminal g w (fun j=>((j+1:ℕ):R)*massZero (j+1)) 0=
    ((1:ℕ):R)*readTerminal g w massZero 1 at s
  rw [m,read_sub_terminal,Nat.cast_one,one_mul] at s
  change _=((1:ℕ):R)*q.z*readTerminal g w massZero 1-q.x*readTerminal g w massZero 0
  rw [Nat.cast_one,one_mul,←s]
  ring

private theorem swap_marks (g : R) (a b : Pair R) (w : List (Option (Pair R))) (f : ℕ→R) (j : ℕ) :
    readTerminal g (some a::some b::w) f j=readTerminal g (some b::some a::w) f j := by
  simp only [readTerminal]
  ring

/-- The five-mark functional has no omitted row choice. -/
def centerTwoFullBare (g : R) (p : Fin 6→Pair R) : R :=
  readTerminal g [some (p 0),some (p 1),some (p 2),some (p 3),some (p 4)] (fun j=>(mass (j+1):R)) 0

theorem center_two_bare_bracket_full (g : R) (p : Fin 6→Pair R) (i : Fin 3) :
    centerTwoBareBracket g p i=centerTwoFullBare g p := by
  fin_cases i
  · exact prepend_four g (p 0) (p 1) (p 2) (p 3) (p 4)
  · refine (prepend_four g (p 1) (p 0) (p 2) (p 3) (p 4)).trans ?_
    exact swap_marks g (p 1) (p 0) [some (p 2),some (p 3),some (p 4)] massZero 0
  · refine (prepend_four g (p 2) (p 0) (p 1) (p 3) (p 4)).trans ?_
    rw [swap_marks g (p 2) (p 0) [some (p 1),some (p 3),some (p 4)] massZero 0]
    let w:=[some (p 2),some (p 1),some (p 3),some (p 4)]
    let w':=[some (p 1),some (p 2),some (p 3),some (p 4)]
    have h (j : ℕ) : readTerminal g w massZero j=readTerminal g w' massZero j :=
      swap_marks g (p 2) (p 1) [some (p 3),some (p 4)] massZero j
    change ((1:ℕ):R)*(p 0).z*readTerminal g w massZero 1-(p 0).x*readTerminal g w massZero 0=
      ((1:ℕ):R)*(p 0).z*readTerminal g w' massZero 1-(p 0).x*readTerminal g w' massZero 0
    rw [h 0,h 1]

theorem center_two_bare_bracket_equal (g : R) (p : Fin 6→Pair R) (i j : Fin 3) :
    centerTwoBareBracket g p i=centerTwoBareBracket g p j :=
  (center_two_bare_bracket_full g p i).trans (center_two_bare_bracket_full g p j).symm

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Suffix
