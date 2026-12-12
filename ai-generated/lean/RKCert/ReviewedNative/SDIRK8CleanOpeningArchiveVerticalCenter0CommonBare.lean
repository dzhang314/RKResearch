module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0SparseRear
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2CommonBareBracket
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2FactoredRows
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2CommonBareBracket
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2TerminalBareWord
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveQ0Factor
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! At the peeled literal center zero, all three BE brackets are
exactly one five-mark read times 16d, by the moment recurrence on
j+3≤7. No numerical value or nonzero clock is used. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Terminal
open SmallProjectiveCubicCut ArchiveQ0 IntegralWord
open VerticalCenter0Sparse VerticalCenter2Suffix

variable {R : Type*} [CommRing R]

private def zeroMass3 (j : ℕ) : R := (mass (j+3):R)
private def zeroMass4 (j : ℕ) : R := (mass (j+4):R)

private theorem zero_read_linear (g s t : R) (w : List (Option (Pair R)))
    (F H : ℕ→R) (j : ℕ) :
    readTerminal g w (fun k=>s*F k+t*H k) j=
      s*readTerminal g w F j+t*readTerminal g w H j := by
  induction w generalizing j with
  | nil=>rfl
  | cons a w ih=>
    cases a <;> simp only [readTerminal,ih] <;> ring

private theorem zero_prepend_four (g : R) (q a b c d : Pair R) :
    let w:=[some a,some b,some c,some d]
    (q.z-q.x)*readTerminal g w zeroMass3 0-3*q.z*readTerminal g w zeroMass4 0=
      readTerminal g (some q::w) zeroMass3 0 := by
  let w:=[some a,some b,some c,some d]
  have m : readTerminal g w (fun j=>((j+1:ℕ):R)*zeroMass3 (j+1)) 0=
      readTerminal g w (fun j=>1*zeroMass3 j+(-3)*zeroMass4 j) 0 := by
    apply read_congr
    intro j hj
    have hs : j≤4 := hj
    have b : j+3≤7 := by omega
    have e:=congrArg (fun n : ℕ=>(n:R)) (mass_step (j:=j+3) b)
    rw [Nat.cast_mul] at e
    change (mass (j+3):R)=((j+4:ℕ):R)*(mass (j+4):R) at e
    change ((j+1:ℕ):R)*(mass (j+1+3):R)=
      1*(mass (j+3):R)+(-3)*(mass (j+4):R)
    rw [show j+1+3=j+4 by omega,e]
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    ring
  have s:=read_step_marked g [a,b,c,d] zeroMass3 0
  change readTerminal g w (fun j=>((j+1:ℕ):R)*zeroMass3 (j+1)) 0=
    ((1:ℕ):R)*readTerminal g w zeroMass3 1 at s
  rw [m,zero_read_linear] at s
  simp only [Nat.cast_one,one_mul] at s
  change _=((1:ℕ):R)*q.z*readTerminal g w zeroMass3 1-q.x*readTerminal g w zeroMass3 0
  rw [Nat.cast_one,one_mul,←s]
  ring

def centerZeroFullBare (g : R) (p : Fin 6→Pair R) : R :=
  readTerminal g [some (p 0),some (p 1),some (p 2),some (p 3),some (p 4)] (fun j=>(mass (j+3):R)) 0

private def zeroFourBare (g : R) (p : Fin 6→Pair R) (i : Fin 3) (F : ℕ→R) : R :=
  readTerminal g (archivePairWord p (omitThree i)) F 0

private theorem zero_common_bare (g : R) (p : Fin 6→Pair R) (i : Fin 3) :
    let q:=ordinaryPair p i
    (q.z-q.x)*zeroFourBare g p i zeroMass3-3*q.z*zeroFourBare g p i zeroMass4=
      centerZeroFullBare g p := by
  fin_cases i
  · exact zero_prepend_four g (p 0) (p 1) (p 2) (p 3) (p 4)
  · refine (zero_prepend_four g (p 1) (p 0) (p 2) (p 3) (p 4)).trans ?_
    exact swap_marks g (p 1) (p 0) [some (p 2),some (p 3),some (p 4)] zeroMass3 0
  · refine (zero_prepend_four g (p 2) (p 0) (p 1) (p 3) (p 4)).trans ?_
    rw [swap_marks g (p 2) (p 0) [some (p 1),some (p 3),some (p 4)] zeroMass3 0]
    let w:=[some (p 2),some (p 1),some (p 3),some (p 4)]
    let w':=[some (p 1),some (p 2),some (p 3),some (p 4)]
    have h (j : ℕ) : readTerminal g w zeroMass3 j=readTerminal g w' zeroMass3 j :=
      swap_marks g (p 2) (p 1) [some (p 3),some (p 4)] zeroMass3 j
    change ((1:ℕ):R)*(p 0).z*readTerminal g w zeroMass3 1-(p 0).x*readTerminal g w zeroMass3 0=
      ((1:ℕ):R)*(p 0).z*readTerminal g w' zeroMass3 1-(p 0).x*readTerminal g w' zeroMass3 0
    rw [h 0,h 1]

private theorem zero_word_F (g : R) (p : Fin 6→Pair R) (i : Fin 3) :
    finishWord p i (readSuffix g p (signedArchiveFlow g (0:R) []))=
      (-4:R)*zeroFourBare g p i zeroMass3 := by
  let w:=archivePairWord p (omitThree i)
  have len : w.length=4 := full_word_length p i
  rw [full_word_read]
  change readTerminal g w (signedArchiveFlow g (0:R) []) 0=_
  have eq : readTerminal g w (signedArchiveFlow g (0:R) []) 0=
      readTerminal g w (fun j=>(-4:R)*zeroMass3 j+(0:R)*zeroMass3 j) 0 := by
    apply read_congr
    intro j hj
    rw [len,zero_add] at hj
    simpa only [zeroMass3,zero_mul,add_zero] using center_zero_head g j (by omega)
  rw [eq,zero_read_linear]
  simp only [zeroFourBare,w,zero_mul,add_zero]

private theorem zero_word_H (g : R) (p : Fin 6→Pair R) (i : Fin 3) :
    finishWord p i (readSuffix g p (signedArchiveFlow g (0:R) [none]))=
      (-4:R)*zeroFourBare g p i zeroMass4+4*g*zeroFourBare g p i zeroMass3 := by
  let w:=archivePairWord p (omitThree i)
  have len : w.length=4 := full_word_length p i
  rw [full_word_read]
  change readTerminal g w (signedArchiveFlow g (0:R) [none]) 0=_
  have eq : readTerminal g w (signedArchiveFlow g (0:R) [none]) 0=
      readTerminal g w (fun j=>(-4:R)*zeroMass4 j+4*g*zeroMass3 j) 0 := by
    apply read_congr
    intro j hj
    rw [len,zero_add] at hj
    exact center_zero_hop g j hj
  rw [eq,zero_read_linear]
  rfl

theorem center_zero_common_terminal_BE (g d : R) (p : Fin 6→Pair R) (i : Fin 3) :
    let q:=ordinaryPair p i
    archiveCenterBE 0 (0:R) (g*q.z) (q.z-q.x) (factoredNodal 0 0 g 0 p d i)=
      16*d*centerZeroFullBare g p := by
  let q:=ordinaryPair p i
  let F:=zeroFourBare g p i zeroMass3
  let H:=zeroFourBare g p i zeroMass4
  have b : (q.z-q.x)*F-3*q.z*H=centerZeroFullBare g p := zero_common_bare g p i
  have N : factoredNodal 0 0 g 0 p d i=
      ⟨0,-(d*((-4:R)*F)),-q.z*d*((-4:R)*H+4*g*F)⟩ := by
    simp only [factoredNodal,zero_word_F,zero_word_H,q,F,H,
      zero_mul,neg_zero,zero_sub]
  change archiveCenterBE 0 (0:R) (g*q.z) (q.z-q.x) (factoredNodal 0 0 g 0 p d i)=_
  rw [center_zero_BE,N]
  change (-24*(g*q.z)+12*(q.z-q.x))*0-
    12*(-q.z*d*((-4:R)*H+4*g*F))-(12*(g*q.z)-4*(q.z-q.x))*(-(d*((-4:R)*F)))=_
  linear_combination (16*d)*b

theorem center_zero_common_terminal_ZE (g d : R) (p : Fin 6→Pair R) (i : Fin 3) :
    let q:=ordinaryPair p i
    archiveCenterZE 0 (0:R) (g*q.z) (q.z-q.x) (factoredNodal 0 0 g 0 p d i)=
      (q.z-q.x)^2*(16*d*centerZeroFullBare g p) := by
  let q:=ordinaryPair p i
  have h : (factoredNodal 0 0 g 0 p d i).main=0 := by
    simp only [factoredNodal,zero_mul]
  change archiveCenterZE 0 (0:R) (g*q.z) (q.z-q.x) (factoredNodal 0 0 g 0 p d i)=_
  rw [center_zero_ZE,center_zero_common_terminal_BE,h,mul_zero,add_zero]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Terminal
