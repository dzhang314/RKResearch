module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2SuffixProducts
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! A factored expression read for the three ordinary archive
words, sharing precisely the checked suffix products. No new
numerical decides and no cofactor or clock denominator cancelled. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Coefficients
open SmallProjectiveCubicCut IntegralWord
open NormalizedTable VerticalCenter2Suffix
open ArchiveQ0 ArchiveQ0.ExteriorPencil.ReducedDeck
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing
open _root_.RKResearch.Certified.PolynomialFourColumnGuard

local infixl:65 " ⊞ " => Packing.Expr.plus
local infixl:65 " ⊟ " => Packing.Expr.minus
local infixl:70 " ⊠ " => Packing.Expr.times

def constE (c : ℤ) : Expr := .atom [c]
def xExpr : Expr := .atom [0,1]
def R0Expr : Expr := .atom r0Residue
def R1Expr : Expr := .atom r1Residue
def R2Expr : Expr := .atom r2Residue

theorem read_const {S : Type*} [CommRing S] (g : S) (c : ℤ) :
    Packing.read g (constE c)=(c:S) := by simp [constE,Packing.read,IntegerPolyRootReplay.eval]

theorem read_xExpr {S : Type*} [CommRing S] (g : S) :
    Packing.read g xExpr=g := by simp [xExpr,Packing.read,IntegerPolyRootReplay.eval]

def headTerm (j : ℕ) : Expr :=
  .coeff ((8*mass (j+1):ℕ):ℤ) (xExpr ⊠ xExpr)

def hopTerm (j : ℕ) : Expr := headTerm (j+1) ⊟ (xExpr ⊠ headTerm j)

def shiftTerm (j : ℕ) : Expr :=
  .coeff ((8*mass (j+1):ℕ):ℤ) (xExpr ⊠ xExpr ⊠ xExpr) ⊟
  .coeff ((12*mass (j+3):ℕ):ℤ) xExpr ⊞ constE ((4*mass (j+4):ℕ):ℤ)

theorem head_term_read {S : Type*} [CommRing S] (g : S) (j : ℕ) (budget : j≤5) :
    signedArchiveFlow g (2:S) [] j=Packing.read g (headTerm j) := by
  rw [signed_archive_head_basis g (2:S) j (by omega)]
  simp [headTerm,Packing.read,read_xExpr]
  ring

theorem hop_term_read {S : Type*} [CommRing S] (g : S) (j : ℕ) (budget : j≤4) :
    signedArchiveFlow g (2:S) [none] j=Packing.read g (hopTerm j) := by
  rw [Moment.signed_prefix_hop,head_term_read g (j+1) (by omega),head_term_read g j (by omega)]
  simp [hopTerm,Packing.read,read_xExpr]

theorem shift_term_read {S : Type*} [CommRing S] (g : S) (j : ℕ) :
    moment (verticalShiftQuot g (2:S) 2) j=Packing.read g (shiftTerm j) := by
  simp [shiftTerm,Packing.read,read_xExpr,read_const,verticalShiftQuot,moment,dotFour,basisMoment,Nat.add_assoc]
  ring

def suffixExpr (t : ℕ→Expr) (j : ℕ) : Expr :=
  .coeff ((((j+1)*(j+2)):ℕ):ℤ) (.atom pr0.flatten ⊠ t (j+2)) ⊟
    .coeff ((j+1:ℕ):ℤ) (.atom pr1.flatten ⊠ t (j+1)) ⊞ (.atom pr2.flatten ⊠ t j)

theorem actual_suffix_expr {S : Type*} [CommRing S] (f : PointField→+*S) (g : S)
    (root : IntegerPolyRootReplay.eval VerticalCenter2Record.monicComplement g=0)
    (t : ℕ→S) (e : ℕ→Expr) (j : ℕ)
    (reads : ∀k≤j+2,t k=Packing.read g (e k)) :
    readSuffix g (archiveRawReducedDeck g (559:S) (2:S)) t j=
      Packing.read g (suffixExpr e j) := by
  obtain ⟨a,b,c⟩:=actual_suffix_products f g root
  rw [read_suffix_products,a,b,c,reads (j+2) (le_refl _),reads (j+1) (by omega),reads j (by omega)]
  simp [suffixExpr,Packing.read]
  ring

def pairExpr : Fin 3→Pair Expr :=
  ![⟨.coeff 560 xExpr,constE 1⟩,⟨.coeff 1119 xExpr,constE 1⟩,
    ⟨xExpr ⊠ (.coeff 176 R1Expr ⊟ .coeff 556 R0Expr),R0Expr⟩]

def readPair {S : Type*} [CommRing S] (g : S) (p : Pair Expr) : Pair S :=
  ⟨Packing.read g p.x,Packing.read g p.z⟩

private theorem pair_ext {S : Type*} (a b : Pair S) (h0 : a.x=b.x) (h1 : a.z=b.z) :
    a=b := by
  cases a
  cases b
  simp_all

theorem actual_pair_expr {S : Type*} [CommRing S] (f : PointField→+*S) (g : S) (i : Fin 3) :
    ordinaryPair (archiveRawReducedDeck g (559:S) (2:S)) i=readPair g (pairExpr i) := by
  have p : (1031:S)=0 := by simpa only [Int.cast_ofNat] using prime_int_zero f
  have guard : rearGuard (559:S)=(176:S) := by
    calc
      _=(30294167106396492:S):=by norm_num [rearGuard]
      _=_:=by linear_combination (29383285263236:S)*p
  apply pair_ext
  · fin_cases i
    · simp [ordinaryPair,omitThree,archiveOpeningIndex,archiveRawReducedDeck,reducedClockDeck,pairExpr,readPair,
        Packing.read,read_xExpr]
      ring
    · simp [ordinaryPair,omitThree,archiveOpeningIndex,archiveRawReducedDeck,reducedClockDeck,pairExpr,readPair,
        Packing.read,read_xExpr]
      ring
    · change reducedCofactors g (559:S) (2:S) (archiveRawNormalizedR g (559:S) (2:S)) 1=
        Packing.read g (xExpr ⊠ (.coeff 176 R1Expr ⊟ .coeff 556 R0Expr))
      simp [reducedCofactors,undo,residualCofactors,cut,guard,Packing.read,read_xExpr,R0Expr,R1Expr,
        actual_raw_R0_read f,actual_raw_R1_read f]
      ring
  · fin_cases i
    · simp [ordinaryPair,omitThree,archiveOpeningIndex,archiveRawReducedDeck,reducedClockDeck,pairExpr,readPair,
        read_const]
    · simp [ordinaryPair,omitThree,archiveOpeningIndex,archiveRawReducedDeck,reducedClockDeck,pairExpr,readPair,
        read_const]
    · exact actual_raw_R0_read f g

def firstTap (i : Fin 3) : Fin 3 := ![1,0,0] i
def secondTap (i : Fin 3) : Fin 3 := ![2,2,1] i

private theorem first_tap_eq (i : Fin 3) :
    firstMark i=archiveOpeningIndex (omitThree (firstTap i)) := by
  fin_cases i <;> rfl

private theorem second_tap_eq (i : Fin 3) :
    secondMark i=archiveOpeningIndex (omitThree (secondTap i)) := by
  fin_cases i <;> rfl

def wordExpr (i : Fin 3) (t : ℕ→Expr) : Expr :=
  let a:=pairExpr (firstTap i)
  let b:=pairExpr (secondTap i)
  .coeff 2 (a.z ⊠ b.z ⊠ suffixExpr t 2) ⊟
    ((a.z ⊠ b.x ⊞ a.x ⊠ b.z) ⊠ suffixExpr t 1) ⊞ (a.x ⊠ b.x ⊠ suffixExpr t 0)

theorem actual_word_expr {S : Type*} [CommRing S] (f : PointField→+*S) (g : S)
    (root : IntegerPolyRootReplay.eval VerticalCenter2Record.monicComplement g=0)
    (i : Fin 3) (t : ℕ→S) (e : ℕ→Expr) (reads : ∀k≤4,t k=Packing.read g (e k)) :
    let p:=archiveRawReducedDeck g (559:S) (2:S)
    finishWord p i (readSuffix g p t)=Packing.read g (wordExpr i e) := by
  let p:=archiveRawReducedDeck g (559:S) (2:S)
  change finishWord p i (readSuffix g p t)=Packing.read g (wordExpr i e)
  have a : p (firstMark i)=readPair g (pairExpr (firstTap i)) := by
    rw [first_tap_eq]
    exact actual_pair_expr f g (firstTap i)
  have b : p (secondMark i)=readPair g (pairExpr (secondTap i)) := by
    rw [second_tap_eq]
    exact actual_pair_expr f g (secondTap i)
  have h (j : ℕ) (hj : j≤2) : readSuffix g p t j=Packing.read g (suffixExpr e j) :=
    actual_suffix_expr f g root t e j (fun k hk=>reads k (by omega))
  unfold finishWord twoMarks
  rw [a,b,h 0 (by decide),h 1 (by decide),h 2 (by decide)]
  simp [wordExpr,readPair,Packing.read]
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Coefficients
