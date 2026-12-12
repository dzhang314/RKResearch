module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0Column0
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Exact scalar reads of the three coordinates of column 1.
No raw cofactor or incidence determinant is computed. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Sparse
open NormalizedTable IntegerPolyRootReplay IntegerPolyRootReplay.Packing

def column1Data : Fin 3→ZP := ![[-7699936637783937024,485675919519386867712,-12966936492442306411520,190843870900865402056704,-1696272532744712465141760,9389568381905340576890880,-32209291395280726137815040,65748250716877126147276800,-72409095322217078122414080,32950758582305489299046400],[-107799112928975118336,5774791389107153688576,-127756272093292166295552,1516327545591522926223360,-10502035582335978123878400,43251039264723788320542720,-102974565997170208474398720,129441169972691594571939840,-65901517164610978598092800],[-53899556464487559168,2860155960651833647104,-62516131667230068760576,731686092495545368645632,-4989507246111205581926400,20219890463013519317544960,-47446899527356259860500480,59228791889294882402795520,-30754041343485123345776640]]

private theorem column1_checks (j : Fin 3) :
    equalCheck (2^128) (packedCenter0Entry 1 j) (.atom (column1Data j))=true := by
  fin_cases j <;> decide

theorem actual_center_zero_column_one {R : Type*} [CommRing R] (g : R) (j : Fin 3) :
    normalizedEntry g (559:R) 0 1 j=eval (column1Data j) g :=
  exact_center_zero_entry_of_check g 1 j (column1Data j) (column1_checks j)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Sparse
