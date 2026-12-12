module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2CommonBareBracket
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2CommonBareBracket
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2TerminalBareWord
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveQ0Factor
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! Literal center zero shifts the shared terminal word by three.
The strict hop cancels the explicit diagonal term and the
factorial step makes all three brackets the same five-mark read.
No actual deck entry or terminal scalar is evaluated. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Deck
open SmallProjectiveCubicCut ArchiveQ0 IntegralWord VerticalCenter2Suffix

variable {R : Type*} [CommRing R]

def centerZeroBareWord (g : R) (p : Fin 6→Pair R) (i : Fin 3) (k : ℕ) : R :=
  readTerminal g (archivePairWord p (omitThree i)) (fun j=>(mass (j+k):R)) 0

private theorem zero_head_vector (g : R) :
    rearHead g (0:R)=(![0,0,-4,0] : Fin 4→R) := by
  have a : a0 g (0:R)=0 := by simp [a0]
  have b : a1 g (0:R)=0 := by simp [a1]
  have c : a2 (0:R)=-4 := by unfold a2; ring
  simp only [rearHead,a,b,c]

private theorem zero_hop_vector (g : R) :
    rearHop g (0:R)=(![0,0,4*g,-4] : Fin 4→R) := by
  have a : a0 g (0:R)=0 := by simp [a0]
  have b : a1 g (0:R)=0 := by simp [a1]
  have c : a2 (0:R)=-4 := by unfold a2; ring
  have e : (0:R)-g*(-4)=4*g := by ring
  simp only [rearHop,a,b,c,mul_zero,sub_zero,e]

theorem center_zero_empty_word_bare (g : R) (p : Fin 6→Pair R) (i : Fin 3) :
    finishWord p i (readSuffix g p (signedArchiveFlow g (0:R) []))=
      -4*centerZeroBareWord g p i 3 := by
  let w:=archivePairWord p (omitThree i)
  have len : w.length=4 := full_word_length p i
  have h : readTerminal g w (signedArchiveFlow g (0:R) []) 0=
      readTerminal g w (moment (rearHead g (0:R))) 0 := by
    apply read_congr
    intro j hj
    rw [len,zero_add] at hj
    exact signed_empty g (0:R) j (Nat.le_trans hj (by decide : 4≤5))
  rw [full_word_read]
  change readTerminal g w (signedArchiveFlow g (0:R) []) 0=_
  have app : centerZeroBareWord g p i 3=readTerminal g w (basisMoment 2) 0 := rfl
  rw [h,read_moment,zero_head_vector,app]
  simp [dotFour]

theorem center_zero_hop_word_bare (g : R) (p : Fin 6→Pair R) (i : Fin 3) :
    finishWord p i (readSuffix g p (signedArchiveFlow g (0:R) [none]))=
      -4*(centerZeroBareWord g p i 4-g*centerZeroBareWord g p i 3) := by
  let w:=archivePairWord p (omitThree i)
  have len : w.length=4 := full_word_length p i
  have h : readTerminal g w (signedArchiveFlow g (0:R) [none]) 0=
      readTerminal g w (moment (rearHop g (0:R))) 0 := by
    apply read_congr
    intro j hj
    rw [len,zero_add] at hj
    exact signed_hop g (0:R) j hj
  rw [full_word_read]
  change readTerminal g w (signedArchiveFlow g (0:R) [none]) 0=_
  have app₃ : centerZeroBareWord g p i 3=readTerminal g w (basisMoment 2) 0 := rfl
  have app₄ : centerZeroBareWord g p i 4=readTerminal g w (basisMoment 3) 0 := rfl
  rw [h,read_moment,zero_hop_vector,app₃,app₄]
  simp [dotFour]
  ring

def centerZeroBareBracket (g : R) (p : Fin 6→Pair R) (i : Fin 3) : R :=
  let q:=ordinaryPair p i
  (q.z-q.x)*centerZeroBareWord g p i 3-3*q.z*centerZeroBareWord g p i 4

def centerZeroFullBare (g : R) (p : Fin 6→Pair R) : R :=
  readTerminal g [some (p 0),some (p 1),some (p 2),some (p 3),some (p 4)]
    (fun j=>(mass (j+3):R)) 0

private def massThree (j : ℕ) : R := (mass (j+3):R)
private def massFour (j : ℕ) : R := (mass (j+4):R)

private theorem terminal_word_scale (g s : R) (w : List (Option (Pair R))) (p : ℕ→R) (j : ℕ) :
    readTerminal g w (fun k=>s*p k) j=s*readTerminal g w p j := by
  induction w generalizing j with
  | nil=>rfl
  | cons o w ih=>
    cases o <;> simp only [readTerminal,ih] <;> ring

private theorem prepend_four_offset_three (g : R) (q a b c d : Pair R) :
    let w:=[some a,some b,some c,some d]
    (q.z-q.x)*readTerminal g w massThree 0-3*q.z*readTerminal g w massFour 0=
      readTerminal g (some q::w) massThree 0 := by
  let w:=[some a,some b,some c,some d]
  have m : readTerminal g w (fun j=>((j+1:ℕ):R)*massThree (j+1)) 0=
      readTerminal g w (fun j=>massThree j-3*massFour j) 0 := by
    apply read_congr
    intro j hj
    have hs : j≤4 := hj
    have b : j+3≤7 := Nat.add_le_add_right hs 3
    have e := congrArg (fun n : ℕ=>(n:R)) (mass_step (j:=j+3) b)
    rw [Nat.cast_mul] at e
    change (mass (j+3):R)=((j+4:ℕ):R)*(mass (j+4):R) at e
    change ((j+1:ℕ):R)*(mass (j+4):R)=(mass (j+3):R)-3*(mass (j+4):R)
    rw [e]
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    ring
  have s:=read_step_marked g [a,b,c,d] massThree 0
  change readTerminal g w (fun j=>((j+1:ℕ):R)*massThree (j+1)) 0=
    ((1:ℕ):R)*readTerminal g w massThree 1 at s
  rw [m,read_sub_terminal,terminal_word_scale,Nat.cast_one,one_mul] at s
  change _=((1:ℕ):R)*q.z*readTerminal g w massThree 1-q.x*readTerminal g w massThree 0
  rw [Nat.cast_one,one_mul,←s]
  ring

/-- All three ordinary brackets come from the same word. The
offset-3 factorial step only uses j+3≤7. -/
theorem center_zero_bare_bracket_full (g : R) (p : Fin 6→Pair R) (i : Fin 3) :
    centerZeroBareBracket g p i=centerZeroFullBare g p := by
  fin_cases i
  · exact prepend_four_offset_three g (p 0) (p 1) (p 2) (p 3) (p 4)
  · refine (prepend_four_offset_three g (p 1) (p 0) (p 2) (p 3) (p 4)).trans ?_
    exact swap_marks g (p 1) (p 0) [some (p 2),some (p 3),some (p 4)] massThree 0
  · refine (prepend_four_offset_three g (p 2) (p 0) (p 1) (p 3) (p 4)).trans ?_
    rw [swap_marks g (p 2) (p 0) [some (p 1),some (p 3),some (p 4)] massThree 0]
    let w:=[some (p 2),some (p 1),some (p 3),some (p 4)]
    let w':=[some (p 1),some (p 2),some (p 3),some (p 4)]
    have h (j : ℕ) : readTerminal g w massThree j=readTerminal g w' massThree j :=
      swap_marks g (p 2) (p 1) [some (p 3),some (p 4)] massThree j
    change ((1:ℕ):R)*(p 0).z*readTerminal g w massThree 1-(p 0).x*readTerminal g w massThree 0=
      ((1:ℕ):R)*(p 0).z*readTerminal g w' massThree 1-(p 0).x*readTerminal g w' massThree 0
    rw [h 0,h 1]

def centerZeroTerminal (g : R) (p : Fin 6→Pair R) (i : Fin 3) : R :=
  let q:=ordinaryPair p i
  let F:=finishWord p i (readSuffix g p (signedArchiveFlow g (0:R) []))
  let H:=finishWord p i (readSuffix g p (signedArchiveFlow g (0:R) [none]))
  (3*g*q.z-(q.z-q.x))*F+3*q.z*H

/-- The strict-hop -g term cancels the displayed 3gq.z term. -/
theorem center_zero_terminal_full_bare (g : R) (p : Fin 6→Pair R) (i : Fin 3) :
    centerZeroTerminal g p i=4*centerZeroFullBare g p := by
  rw [centerZeroTerminal,center_zero_empty_word_bare,center_zero_hop_word_bare,
    ←center_zero_bare_bracket_full g p i]
  unfold centerZeroBareBracket
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Deck
