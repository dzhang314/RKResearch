module

public import QuadraticClear
public import SquareRegisters

@[expose] public section

namespace ERK11Square
open ERKShort Lean.Grind

/-- Algebraic consumer at the actual frozen root-output address. This does
not identify the four cardinal registers or the baseline moments with the
literal physical tableau; those are the separate semantic premises. -/
theorem squareOfFrozenRoot {K : Type} [CommRing K] {v : Nat→K} {iv : K→K}
    (s : SquareSem v iv) (bu bv bt pu pv ht denInv : K)
    (hroot : v (shortOut[7]!)=0)
    (hucomp : bu*(1-v 3)=pu)
    (hvcomp : bv*(1-v 3)=pv)
    (hshiftSplit : v 6*(pu-pv)= -v 151)
    (hnot14 : (1-v 3)*iv (1-v 3)=1)
    (hmean : v 137+v 6*(bu-bv)+bt*(ht-v 1121)=0)
    (huCard : (bu+bv)*(v 1209*(v 3-v 7))=v 1252)
    (heCard : bt*(v 1217*(1-v 7))=v 1287)
    (hunit : ((v 1209*(v 3-v 7))*v 1287)*denInv=1) :
    square (v 1103) (v 1113) (v 1121) (v 6) bu bv bt ht=0 := by
  have hde : v 1031*(1-v 3) = -v 151 := by
    rw [signedDifference s]
    calc
      _ = (-v 151)*((1-v 3)*iv (1-v 3)) := by grind
      _ = _ := by rw [hnot14]; grind
  have hd := gapFromComplement (v 151) (1-v 3) (iv (1-v 3)) (v 6) bu bv pu pv
    (v 1031) hnot14 hucomp hvcomp hshiftSplit hde
  have he := endFromMass (v 137) (v 6) bu bv bt ht (v 1121)
    (v 1031) (v 1032) hd (restoredMean s) hmean
  have hr : v 1303=0 := by simpa only [rootOutput] using hroot
  exact squareOfRoot (v 1103) (v 1113) (v 1121) (v 6) bu bv bt ht (v 1031)
    (v 1032) (v 1209*(v 3-v 7)) (v 1217*(1-v 7)) (v 1252) (v 1287)
    denInv hunit hd he huCard heCard ((rawSquare s).symm.trans hr)

#print axioms squareOfFrozenRoot
end ERK11Square

