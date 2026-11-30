module

public import Init

/-! The only new rational prefix, and independent count totals.
The exhaustive mesh search is not formalized by this file. -/

@[expose] public section
namespace RKCert.ReviewedNative.DIRK12OneInternalGap

theorem thirdResidue :
    6*(8:Fin 17)-12*(2:Fin 17)^3=3 ∧ (3:Fin 17)≠0 := by decide

theorem thirdRowImpossible : ∀ t : Fin 17, ¬
    (2*(t*12*2)=12*(2:Fin 17)^2 ∧
     3*(t*12*2^2)=12*(2:Fin 17)^3+3*8) := by decide

theorem totals :
    [12157200,2515590,1597860,863775,306900,286110,76230,53460,39600,29700,
     9900,1980,2970,14850,990,990].sum = (17958105:Nat) ∧
    [1105200,141946,87454,38521,10682,9214,2242,1258,980,530,
     172,34,56,246,6,8].sum = (1398549:Nat) := by decide

#print axioms thirdResidue
#print axioms thirdRowImpossible
#print axioms totals
end RKCert.ReviewedNative.DIRK12OneInternalGap
