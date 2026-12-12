module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveHistoricalMomentTables

@[expose] public section

/-! The literal four corner cofactors and six historical clock
pairs. The middle pairs keep the row/column and numerator signs
of the historical formulas, with no division by a cofactor. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open SmallProjectiveCubicCut GradedPathHeight.MiddlePencil

variable {R : Type*} [CommRing R]

def historicalRawCofactors (g u v : R) : Fin 4→R :=
  let b:=historicalBilinearRows g u v
  let col (f : Bi R→R):=Segre.get f (b 0) (b 1) (b 2)
  let p0:=col Bi.zz
  let p1:=col Bi.xz
  let p2:=col Bi.zx
  let p3:=col Bi.xx
  ![Segre.det p1 p2 p3,-Segre.det p0 p2 p3,Segre.det p0 p1 p3,-Segre.det p0 p1 p2]

theorem historical_raw_cofactors_read (g u v : R) :
    historicalRawCofactors g u v=archivedRawClockCofactors g u v := by
  simp only [historicalRawCofactors,historical_bilinear_rows_read,archivedRawClockCofactors,
    archiveDeletedColumns]

/-- The first middle pair is the output-side perturbation of the
front clock and therefore uses the row cross. -/
def historicalMiddlePair (g u v : R) (q : Fin 4→R) (front : Bool) : Pair R :=
  let B:=historicalTable g u v .mass ⟨q 1,q 0⟩ ⟨q 2,q 0⟩
  let K:=historicalTable g u v .clock ⟨q 1,q 0⟩ ⟨q 2,q 0⟩
  let T:=historicalTable g u v .strict ⟨q 1,q 0⟩ ⟨q 2,q 0⟩
  if front then
    ⟨T false false*K true false-T true false*K false false,
      T false false*B true false-T true false*B false false⟩
  else
    ⟨T false false*K false true-T false true*K false false,
      T false false*B false true-T false true*B false false⟩

theorem historical_middle_pair_read (g u v : R) (q : Fin 4→R) (front : Bool) :
    historicalMiddlePair g u v q front=archiveCofactorMiddle g u v q front := by
  cases front <;> simp [historicalMiddlePair,historical_cofactor_table_read,historicalWord,
    archiveCofactorMiddle,rowCross,colCross]

def historicalSixPairs (g u v : R) (q : Fin 4→R) : Fin 6→Pair R :=
  ![⟨g*(1+u),1⟩,⟨g*(1+2*u),1⟩,⟨q 1,q 0⟩,historicalMiddlePair g u v q true,
    historicalMiddlePair g u v q false,⟨q 0-q 2,q 0⟩]

theorem historical_six_pairs_read (g u v : R) (q : Fin 4→R) :
    historicalSixPairs g u v q=archiveCofactorDeck g u v q := by
  simp only [historicalSixPairs,historical_middle_pair_read,archiveCofactorDeck]

def historicalFifthData (g u v : R) (q : Fin 4→R) : Pair R :=
  let T:=historicalTable g u v .strict ⟨q 1,q 0⟩ ⟨q 2,q 0⟩
  ⟨T false true,q 0*T false false⟩

theorem historical_fifth_data_read (g u v : R) (q : Fin 4→R) :
    historicalFifthData g u v q=archiveCofactorFifth g u v q := by
  simp only [historicalFifthData,historical_cofactor_table_read,historicalWord,archiveCofactorFifth]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
