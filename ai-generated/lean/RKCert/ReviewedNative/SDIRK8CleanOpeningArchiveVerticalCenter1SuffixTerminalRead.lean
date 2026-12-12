module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1SuffixProducts
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2SuffixProducts
import Mathlib.Tactic.Ring

@[expose] public section

/-! The stock signed read through the two shared suffix marks,
for terminal indices zero through two. The three product values
can be literal expression reads or separately fitted polynomial
reads. No terminal source or row coefficient is computed here. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
open SmallProjectiveCubicCut
open VerticalCenter2Suffix (readSuffix)
open VerticalCenter2Coefficients (read_suffix_products)
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

local infixl:65 " ⊞ " => Packing.Expr.plus
local infixl:65 " ⊟ " => Packing.Expr.minus
local infixl:70 " ⊠ " => Packing.Expr.times

def centerOneSuffixTerminalExpr (S : Fin 3→Expr) (T : ℕ→Expr) (j : ℕ) : Expr :=
  .coeff (((j+1)*(j+2):ℕ):ℤ) (S 0 ⊠ T (j+2)) ⊟
    .coeff ((j+1:ℕ):ℤ) (S 1 ⊠ T (j+1)) ⊞ S 2 ⊠ T j

variable {R : Type*} [CommRing R]

abbrev CenterOneSuffixReads (g : R) (p : Fin 6→Pair R) (S : Fin 3→Expr) : Prop :=
  (p 3).z*(p 4).z=Packing.read g (S 0) ∧
    (p 3).z*(p 4).x+(p 3).x*(p 4).z=Packing.read g (S 1) ∧
    (p 3).x*(p 4).x=Packing.read g (S 2)

/-- The negative one-tap and positive two-tap weights are inherited
from the stock two-mark suffix. Only source indices through four
are needed for the ordinary opening's three terminal reads. -/
theorem center_one_suffix_terminal_of_products (g : R) (p : Fin 6→Pair R) (S : Fin 3→Expr)
    (sRead : CenterOneSuffixReads g p S) (t : ℕ→R) (T : ℕ→Expr)
    (tRead : ∀k≤4,t k=Packing.read g (T k)) (j : ℕ) (small : j≤2) :
    readSuffix g p t j=Packing.read g (centerOneSuffixTerminalExpr S T j) := by
  obtain ⟨s0,s1,s2⟩:=sRead
  rw [read_suffix_products,s0,s1,s2,tRead (j+2) (by omega),tRead (j+1) (by omega),
    tRead j (by omega)]
  simp only [centerOneSuffixTerminalExpr,Packing.read,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
  ring

/-- Specialize to the actual compact center-one deck; none of the
ordinary terminal sources are silently replaced by residues. -/
theorem actual_center_one_suffix_terminal_of_fit (g : R) (C : Fin 4→Fin 3→ZP)
    (fit : CenterOneColumnFits g C) (t : ℕ→R) (T : ℕ→Expr)
    (tRead : ∀k≤4,t k=Packing.read g (T k)) (j : ℕ) (small : j≤2) :
    readSuffix g (archiveRawReducedDeck g (559:R) (1:R)) t j=
      Packing.read g (centerOneSuffixTerminalExpr
        (centerOneSuffixProducts C (centerOneCompactRawThree C)) T j) :=
  center_one_suffix_terminal_of_products g (archiveRawReducedDeck g (559:R) (1:R))
    (centerOneSuffixProducts C (centerOneCompactRawThree C))
    (actual_center_one_suffix_products_of_fit g C fit) t T tRead j small

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
