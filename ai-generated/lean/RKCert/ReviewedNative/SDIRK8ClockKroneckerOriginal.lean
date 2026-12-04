module

public import RKCert.ReviewedNative.SDIRK8ClockKroneckerMinors
public import RKCert.ReviewedNative.SDIRK8RegularIntegralClockCofactor

@[expose] public section

/-! Integer specialization of the first ratio. The second ratio and
the diagonal remain variables, with no nonvanishing hypotheses. -/
namespace RKResearch.Certified.Graded.DepthNine.RegularClock.KroneckerSource
open IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker SmallProjectiveCubicCut
open DepthEight.MarkedCell

local infixl:65 " ⊞ " => Circuit.add
local infixl:65 " ⊟ " => Circuit.sub
local infixl:70 " ⊠ " => Circuit.mul

def intC (a : ℤ) : Circuit:=.atom [a]
def panelC (z : Circuit) (f : ℕ→Circuit) :=
  f 0 ⊞ z ⊠ (f 1 ⊞ z ⊠ (f 2 ⊞ z ⊠ f 3))

def cellC (k : ℤ) (p : Cell) :=
  panelC .y (fun j=>panelC (intC k) (fun i=>.atom (p j i)))

def blockC (k : ℤ) (m : Fin 3→Fin 3→Cell) : NineCells Circuit :=fun i j=>
  if i=1 then cellC k (m 2 j) ⊟ cellC k (m 1 j) else cellC k (m i j)

def integralC (k : ℤ) :=
  let p:=blockC k cellsStrict
  gateC (fourC (minorC p)) (fourC (polarC (blockC k cellsMass) p))
    (fourC (polarC (blockC k cellsClock) p))

theorem cell_value {R : Type*} [CommRing R] (g v : R) (k : ℤ) (p : Cell) :
    Kronecker.value g v (cellC k p)=DepthEight.MarkedCell.value p g (k:R) v := by
  simp only [cellC,panelC,intC,Kronecker.value,IntegerPolyRootReplay.eval,mul_zero,add_zero,
    DepthEight.MarkedCell.value,panel]

theorem block_value {R : Type*} [CommRing R] (g v : R) (k : ℤ) (m : Fin 3→Fin 3→Cell) :
    (fun i j=>Kronecker.value g v (blockC k m i j))=intCells m g (k:R) v := by
  funext i j
  by_cases h : i=1 <;> simp only [blockC,intCells,reflected,h,ite_true,ite_false,Kronecker.value,cell_value]

theorem original_value {R : Type*} [CommRing R] (g v : R) (k : ℤ) :
    Kronecker.value g v (integralC k)=integralCofactor g (k:R) v := by
  simp only [integralC,integralCofactor,evaluate_gate,four_minor,four_polar,block_value]

end RKResearch.Certified.Graded.DepthNine.RegularClock.KroneckerSource
