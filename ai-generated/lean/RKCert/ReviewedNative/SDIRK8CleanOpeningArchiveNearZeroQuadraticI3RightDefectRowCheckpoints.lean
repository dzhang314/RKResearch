module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightDefectMarkedExpr
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightDefectPremixExpr
import Mathlib.Tactic.FinCases

@[expose] public section

/-! One radix, literal rather than a large exponent. Each operand
checkpoint binds its own signed radical limb to the existing exact source;
only after the checkpoints does a small atom cross pay the final read. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (ZP eval)
open IntegerPolyRootReplay.Packing (lowEqualCheck read_of_low_packed)

def quadraticI3DefectLiteralBase : ℕ :=
  0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

abbrev QuadraticI3DefectRowExprs := Fin 4→QuadraticI3DefectExpr
abbrev QuadraticI3DefectRowTapes := Fin 4→QuadraticTimeTapes

def quadraticI3DefectPremixOperands : QuadraticI3DefectRowExprs :=
  let T:=i3DEStrict 16
  let J:=i3DEFrozen 16
  ![i3DEPremixDot 0 T,i3DEPremixMix J,i3DEPremixDot 0 J,i3DEPremixMix T]

def quadraticI3DefectMarkedOperands : QuadraticI3DefectRowExprs :=
  ![i3DEMarkedRow false false,i3DEMarkedRow true true,
    i3DEMarkedRow false true,i3DEMarkedRow true false]

def quadraticI3DefectOperandCross (p : QuadraticI3DefectRowExprs) : QuadraticI3DefectExpr :=
  i3DSub (i3DMul (p 0) (p 1)) (i3DMul (p 2) (p 3))

theorem quadratic_I3_defect_premix_operand_cross :
    quadraticI3DefectOperandCross quadraticI3DefectPremixOperands=quadraticW0I3RightDefectXFExpr := rfl

theorem quadratic_I3_defect_marked_operand_cross :
    quadraticI3DefectOperandCross quadraticI3DefectMarkedOperands=quadraticW0I3RightDefectRawExpr := rfl

def quadraticI3DefectOperandCheck (n : ℕ) (p : QuadraticI3DefectRowExprs)
    (r : QuadraticI3DefectRowTapes) (i j : Fin 4) : Bool :=
  lowEqualCheck quadraticI3DefectLiteralBase n (p i j) (r i j)

def quadraticI3DefectTerminalCheck (n : ℕ) (r : QuadraticI3DefectRowTapes) (j : Fin 4) (z : ZP) : Bool :=
  lowEqualCheck quadraticI3DefectLiteralBase n (quadraticI3DefectOperandCross (fun i=>i3DAtom (r i)) j) z

private theorem i3D_product_coordinate_subst {R : Type*} [CommRing R] (t : R)
    (a b c d : QuadraticI3DefectExpr)
    (ha : ∀ j,IntegerPolyRootReplay.Packing.read t (a j)=IntegerPolyRootReplay.Packing.read t (c j))
    (hb : ∀ j,IntegerPolyRootReplay.Packing.read t (b j)=IntegerPolyRootReplay.Packing.read t (d j))
    (j : Fin 4) :
    IntegerPolyRootReplay.Packing.read t (i3DMul a b j)=IntegerPolyRootReplay.Packing.read t (i3DMul c d j) := by
  fin_cases j <;> simp [i3DMul,i3DRawMul,IntegerPolyRootReplay.Packing.read,ha,hb]

theorem quadratic_I3_defect_staged_cross_read {R : Type*} [CommRing R] (t : R) (n : ℕ)
    (p : QuadraticI3DefectRowExprs) (r : QuadraticI3DefectRowTapes)
    (nil : t^n=0) (operands : ∀ i j,quadraticI3DefectOperandCheck n p r i j=true)
    (j : Fin 4) (z : ZP) (terminal : quadraticI3DefectTerminalCheck n r j z=true) :
    IntegerPolyRootReplay.Packing.read t (quadraticI3DefectOperandCross p j)=eval z t := by
  have h (i k : Fin 4) : IntegerPolyRootReplay.Packing.read t (p i k)=
      IntegerPolyRootReplay.Packing.read t (i3DAtom (r i) k) :=
    read_of_low_packed t nil (operands i k)
  have cross : IntegerPolyRootReplay.Packing.read t (quadraticI3DefectOperandCross p j)=
      IntegerPolyRootReplay.Packing.read t (quadraticI3DefectOperandCross (fun i=>i3DAtom (r i)) j) := by
    simp only [quadraticI3DefectOperandCross,i3DSub,IntegerPolyRootReplay.Packing.read]
    rw [i3D_product_coordinate_subst t _ _ _ _ (h 0) (h 1) j,
      i3D_product_coordinate_subst t _ _ _ _ (h 2) (h 3) j]
  exact cross.trans (read_of_low_packed t nil terminal)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
