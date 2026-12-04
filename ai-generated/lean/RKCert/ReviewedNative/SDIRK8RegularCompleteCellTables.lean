module

public import RKCert.ReviewedNative.SDIRK8RegularWordBilinear
public import RKCert.ReviewedNative.SDIRK8RegularWordCellEmpty
public import RKCert.ReviewedNative.SDIRK8RegularWordCellC
public import RKCert.ReviewedNative.SDIRK8RegularWordCellCC
public import RKCert.ReviewedNative.SDIRK8RegularWordCellCCC
public import RKCert.ReviewedNative.SDIRK8MarkedCellCCN
public import RKCert.ReviewedNative.SDIRK8MarkedCellCN
public import RKCert.ReviewedNative.SDIRK8MarkedCellCNC
public import RKCert.ReviewedNative.SDIRK8MarkedCellCNN
public import RKCert.ReviewedNative.SDIRK8MarkedCellN
public import RKCert.ReviewedNative.SDIRK8MarkedCellNC
public import RKCert.ReviewedNative.SDIRK8MarkedCellNCC
public import RKCert.ReviewedNative.SDIRK8MarkedCellNCN
public import RKCert.ReviewedNative.SDIRK8MarkedCellNN
public import RKCert.ReviewedNative.SDIRK8MarkedCellNNC
public import RKCert.ReviewedNative.SDIRK8MarkedCellNNN

import Mathlib.Tactic.FinCases

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.RegularClock
open DepthEight.MarkedCell DepthEight.Accelerated ShiftedWords

def cellsMass : Fin 3→Fin 3→Cell := ![![dataNN,dataCN,dataN],
    ![dataNC,dataCC,dataC],
    ![dataN,dataC,dataEmpty]]

theorem nativeMass {K : Type*} [Field K] [CharZero K] (g U V : K) (i j : Fin 3) :
    40320*rawCells g (g*U) (g*V) [] i j=g^6*value (cellsMass i j) g U V := by
  fin_cases i <;> fin_cases j
  · exact cellNN g U V
  · exact cellCN g U V
  · exact cellN g U V
  · exact cellNC g U V
  · exact cellCC g U V
  · exact cellC g U V
  · exact cellN g U V
  · exact cellC g U V
  · exact cellEmpty g U V

def cellsClock : Fin 3→Fin 3→Cell := ![![dataNCN,dataCCN,dataCN],
    ![dataNCC,dataCCC,dataCC],
    ![dataNC,dataCC,dataC]]

theorem nativeClock {K : Type*} [Field K] [CharZero K] (g U V : K) (i j : Fin 3) :
    40320*rawCells g (g*U) (g*V) [.mark 0] i j=g^6*value (cellsClock i j) g U V := by
  fin_cases i <;> fin_cases j
  · exact cellNCN g U V
  · exact cellCCN g U V
  · exact cellCN g U V
  · exact cellNCC g U V
  · exact cellCCC g U V
  · exact cellCC g U V
  · exact cellNC g U V
  · exact cellCC g U V
  · exact cellC g U V

def cellsStrict : Fin 3→Fin 3→Cell := ![![dataNNN,dataCNN,dataNN],
    ![dataNNC,dataCNC,dataNC],
    ![dataNN,dataCN,dataN]]

theorem nativeStrict {K : Type*} [Field K] [CharZero K] (g U V : K) (i j : Fin 3) :
    40320*rawCells g (g*U) (g*V) [.hop g] i j=g^6*value (cellsStrict i j) g U V := by
  fin_cases i <;> fin_cases j
  · exact cellNNN g U V
  · exact cellCNN g U V
  · exact cellNN g U V
  · exact cellNNC g U V
  · exact cellCNC g U V
  · exact cellNC g U V
  · exact cellNN g U V
  · exact cellCN g U V
  · exact cellN g U V

end RKResearch.Certified.Graded.DepthNine.RegularClock
