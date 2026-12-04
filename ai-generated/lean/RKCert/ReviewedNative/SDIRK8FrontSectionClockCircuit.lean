module

public import RKCert.ReviewedNative.SDIRK8FrontSectionRawCircuit
public import RKCert.ReviewedNative.SDIRK8FrontClockPencil

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock.Section3
open IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker SmallProjectiveCubicCut KroneckerSource DepthEight.MarkedCell
local infixl:65 " ⊞ " => Circuit.add
local infixl:65 " ⊟ " => Circuit.sub
local infixl:70 " ⊠ " => Circuit.mul

def paidCell (p : Cell) := panelC variableC (fun j=>panelC variableC (fun i=>intC (IntegerPolyRootReplay.eval (p j i) (3:ℤ))))
def paidBlock (m : Fin 3→Fin 3→Cell) : NineCells Circuit:=fun i j=>
  if i=1 then paidCell (m 2 j) ⊟ paidCell (m 1 j) else paidCell (m i j)

def strictC := fourC (minorC (paidBlock cellsStrict))
def mixedC := fourC (polarC (paidBlock cellsMass) (paidBlock cellsStrict))

def wedgeC (r t : Bi Circuit) : Fin 3→Circuit :=
  ![r.zz ⊠ t.zx ⊟ t.zz ⊠ r.zx,
    intC 3 ⊠ (r.xz ⊠ t.zx ⊞ r.zz ⊠ t.xx ⊟ t.xz ⊠ r.zx ⊟ t.zz ⊠ r.xx),
    powC (intC 3) 2 ⊠ (r.xz ⊠ t.xx ⊟ t.xz ⊠ r.xx)]

variable {R : Type*} [CommRing R]

theorem cell_read (u x : R) (p : Cell) : Kronecker.value u x (paidCell p)=DepthEight.MarkedCell.value p (3:R) u u := by
  have h (a : ZP) : ((IntegerPolyRootReplay.eval a (3:ℤ):ℤ):R)=IntegerPolyRootReplay.eval a (3:R) := by
    simpa only [Int.coe_castRingHom,Int.cast_ofNat] using Kronecker.map_horner (Int.castRingHom R) (3:ℤ) a
  simp only [paidCell,panelC,Kronecker.value,intC_value,variable_value,h,DepthEight.MarkedCell.value,panel]

theorem block_read (u x : R) (m : Fin 3→Fin 3→Cell) :
    (fun i j=>Kronecker.value u x (paidBlock m i j))=intCells m (3:R) u u := by
  funext i j
  by_cases h : i=1 <;> simp only [paidBlock,intCells,reflected,h,ite_true,ite_false,Kronecker.value,cell_read]

theorem strict_read (u x : R) : biValue u x strictC=integralRows (3:R) u u 0 :=by
  change biValue u x (fourC (minorC (paidBlock cellsStrict)))=strictForm (intCells cellsStrict (3:R) u u)
  rw [four_minor,block_read]

theorem mixed_read (u x : R) : biValue u x mixedC=integralRows (3:R) u u 1 :=by
  change biValue u x (fourC (polarC (paidBlock cellsMass) (paidBlock cellsStrict)))=
    mixedForm (intCells cellsMass (3:R) u u) (intCells cellsStrict (3:R) u u)
  rw [four_polar,block_read,block_read]

def clockComponents (g u v : R) : Fin 3→R :=
  let r:=integralRows g u v 0;let t:=integralRows g u v 1
  ![constant r t,linear g r t,square g r t]

theorem wedge_read (u x : R) (j : Fin 3) :
    Kronecker.value u x (wedgeC strictC mixedC j)=clockComponents (3:R) u u j := by
  have h (r t : Bi Circuit) :
      Kronecker.value u x (wedgeC r t j)=
      ![constant (biValue u x r) (biValue u x t),linear (3:R) (biValue u x r) (biValue u x t),
        square (3:R) (biValue u x r) (biValue u x t)] j := by
    fin_cases j <;> simp [wedgeC,constant,linear,square,biValue,Kronecker.value,powC_value,intC_value]
  simpa only [strict_read,mixed_read,clockComponents] using h strictC mixedC

end RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock.Section3
