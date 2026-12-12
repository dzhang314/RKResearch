module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2TerminalClockFactor
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveQ0Factor
import Mathlib.Tactic.Ring

@[expose] public section

/-! Replace the two signed terminal words by two bare integral
moments. Each read uses four marks and only moment indices up to
six. No terminal factor value or inverse is computed. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Suffix
open SmallProjectiveCubicCut ArchiveQ0 IntegralWord

variable {R : Type*} [CommRing R]

def centerTwoBareWord (g : R) (p : Fin 6→Pair R) (i : Fin 3) (k : Fin 2) : R :=
  readTerminal g (archivePairWord p (omitThree i)) (fun j=>(mass (j+k.val+1):R)) 0

private theorem full_word_read (g : R) (p : Fin 6→Pair R) (i : Fin 3) (T : ℕ→R) :
    finishWord p i (readSuffix g p T)=readTerminal g (archivePairWord p (omitThree i)) T 0 := by
  rw [archive_word_shared_suffix]
  exact (read_two_marks g _ _ (suffixWord p) T).symm

omit [CommRing R] in
private theorem full_word_length (p : Fin 6→Pair R) (i : Fin 3) :
    (archivePairWord p (omitThree i)).length=4 := by
  simp only [archive_word_shared_suffix,suffixWord,List.length_cons,List.length_nil]

private theorem literal_head_vector (g : R) :
    rearHead g (2:R)=(![8*g^2,0,0,0] : Fin 4→R) := by
  have a : a0 g (2:R)=8*g^2 := by unfold a0; ring
  have b : a1 g (2:R)=0 := by unfold a1; ring
  have c : a2 (2:R)=0 := by unfold a2; ring
  simp only [rearHead,a,b,c]

private theorem literal_hop_vector (g : R) :
    rearHop g (2:R)=(![-(8*g^3),8*g^2,0,0] : Fin 4→R) := by
  have a : a0 g (2:R)=8*g^2 := by unfold a0; ring
  have b : a1 g (2:R)=0 := by unfold a1; ring
  have c : a2 (2:R)=0 := by unfold a2; ring
  have first : -g*(8*g^2)= -(8*g^3) := by ring
  simp only [rearHop,a,b,c,mul_zero,sub_zero,first]

theorem center_two_empty_word_bare (g : R) (p : Fin 6→Pair R) (i : Fin 3) :
    finishWord p i (readSuffix g p (signedArchiveFlow g (2:R) []))=
      8*g^2*centerTwoBareWord g p i 0 := by
  let w:=archivePairWord p (omitThree i)
  have len : w.length=4 := full_word_length p i
  have h : readTerminal g w (signedArchiveFlow g (2:R) []) 0=
      readTerminal g w (moment (rearHead g (2:R))) 0 := by
    apply read_congr
    intro j hj
    rw [len,zero_add] at hj
    exact signed_empty g (2:R) j (Nat.le_trans hj (by decide : 4≤5))
  rw [full_word_read]
  change readTerminal g w (signedArchiveFlow g (2:R) []) 0=_
  have app₀ : centerTwoBareWord g p i 0=readTerminal g w (basisMoment 0) 0 := rfl
  rw [h,read_moment,literal_head_vector,app₀]
  simp [dotFour]

theorem center_two_hop_word_bare (g : R) (p : Fin 6→Pair R) (i : Fin 3) :
    finishWord p i (readSuffix g p (signedArchiveFlow g (2:R) [none]))=
      8*g^2*(centerTwoBareWord g p i 1-g*centerTwoBareWord g p i 0) := by
  let w:=archivePairWord p (omitThree i)
  have len : w.length=4 := full_word_length p i
  have h : readTerminal g w (signedArchiveFlow g (2:R) [none]) 0=
      readTerminal g w (moment (rearHop g (2:R))) 0 := by
    apply read_congr
    intro j hj
    rw [len,zero_add] at hj
    exact signed_hop g (2:R) j hj
  rw [full_word_read]
  change readTerminal g w (signedArchiveFlow g (2:R) [none]) 0=_
  have app₀ : centerTwoBareWord g p i 0=readTerminal g w (basisMoment 0) 0 := rfl
  have app₁ : centerTwoBareWord g p i 1=readTerminal g w (basisMoment 1) 0 := rfl
  rw [h,read_moment,literal_hop_vector,app₀,app₁]
  simp [dotFour]
  ring

def centerTwoBareBracket (g : R) (p : Fin 6→Pair R) (i : Fin 3) : R :=
  let x:=ordinaryPair p i
  (x.z-x.x)*centerTwoBareWord g p i 0-x.z*centerTwoBareWord g p i 1

/-- The strict hop cancels the explicit `−g*z` in this one terminal
bracket. The remaining literal scalar check needs only two
finite moment sequences, not an incidence determinant. -/
theorem center_two_terminal_bare_bracket (g : R) (p : Fin 6→Pair R) (i : Fin 3) :
    centerTwoTerminal g p i=8*g^2*centerTwoBareBracket g p i := by
  rw [centerTwoTerminal,center_two_empty_word_bare,center_two_hop_word_bare]
  unfold centerTwoBareBracket
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Suffix
