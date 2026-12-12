module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1MiddlePairs

@[expose] public section

/-! The three signed suffix products of the actual center-one
middle pairs. A read of each middle coordinate is supplied by the
symbolic bridge; no coefficient, product remainder, or minor
is computed here. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

local infixl:65 " ⊞ " => Packing.Expr.plus
local infixl:70 " ⊠ " => Packing.Expr.times

def centerOneSuffixProducts (C : Fin 4→Fin 3→ZP) (E : Fin 3→Expr) : Fin 3→Expr :=
  let x3:=centerOneMiddleX3 C E
  let z3:=centerOneMiddleZ3 C E
  let x4:=centerOneMiddleX4 C E
  let z4:=centerOneMiddleZ4 C E
  ![z3 ⊠ z4,z3 ⊠ x4 ⊞ x3 ⊠ z4,x3 ⊠ x4]

variable {R : Type*} [CommRing R]

abbrev CenterOneSuffixProductFits (g : R) (C : Fin 4→Fin 3→ZP) (E : Fin 3→Expr) : Prop :=
  let p:=archiveRawReducedDeck g (559:R) (1:R)
  let s:=centerOneSuffixProducts C E
  (p 3).z*(p 4).z=Packing.read g (s 0) ∧
    (p 3).z*(p 4).x+(p 3).x*(p 4).z=Packing.read g (s 1) ∧
    (p 3).x*(p 4).x=Packing.read g (s 2)

/-- All three products use the same middle deck. The cross term
is the sum of the two directed products, without an inserted 2. -/
theorem actual_center_one_suffix_products_of_reads (g : R) (C : Fin 4→Fin 3→ZP)
    (E : Fin 3→Expr) (fit : CenterOneMiddlePairFits g C E) :
    CenterOneSuffixProductFits g C E := by
  obtain ⟨x3,z3,x4,z4⟩:=fit
  let p:=archiveRawReducedDeck g (559:R) (1:R)
  let s:=centerOneSuffixProducts C E
  change (p 3).z*(p 4).z=Packing.read g (s 0) ∧
    (p 3).z*(p 4).x+(p 3).x*(p 4).z=Packing.read g (s 1) ∧
    (p 3).x*(p 4).x=Packing.read g (s 2)
  rw [x3,z3,x4,z4]
  exact ⟨rfl,rfl,rfl⟩

theorem actual_center_one_suffix_products_of_fit (g : R) (C : Fin 4→Fin 3→ZP)
    (fit : CenterOneColumnFits g C) :
    CenterOneSuffixProductFits g C (centerOneCompactRawThree C) :=
  actual_center_one_suffix_products_of_reads g C (centerOneCompactRawThree C)
    (actual_center_one_middle_pairs_of_fit g C fit)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
