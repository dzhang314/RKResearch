module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C2StrictCircuit
public import RKCert.ReviewedNative.IntegerPackedExprLowPrefix
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C2StrictCircuit
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticTimeCarry
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! Four reduced signed expression limbs. Crucially, the argument of a
product stays an expression, rather than a computed coefficient tape. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (ZP eval shift eval_shift)
open IntegerPolyRootReplay.Packing (Expr data data_eval lowEqualCheck read_of_low_packed)

abbrev QuadraticI3DefectExpr := Fin 4→Expr

def i3DAtom (p : QuadraticTimeTapes) : QuadraticI3DefectExpr := fun j=>.atom (p j)
def i3DConst (a : ℤ) : QuadraticI3DefectExpr := i3DAtom ![[a],[],[],[]]
def i3DAdd (a b : QuadraticI3DefectExpr) : QuadraticI3DefectExpr := fun j=>.plus (a j) (b j)
def i3DSub (a b : QuadraticI3DefectExpr) : QuadraticI3DefectExpr := fun j=>.minus (a j) (b j)
def i3DScale (a : ℤ) (p : QuadraticI3DefectExpr) : QuadraticI3DefectExpr := fun j=>.coeff a (p j)
def i3DShift (n : ℕ) (p : QuadraticI3DefectExpr) : QuadraticI3DefectExpr :=
  fun j=>.times (.atom (shift [1] n)) (p j)
def i3DSum4 (p : Fin 4→QuadraticI3DefectExpr) : QuadraticI3DefectExpr :=
  i3DAdd (i3DAdd (i3DAdd (p 0) (p 1)) (p 2)) (p 3)

def i3DAffine (a b : ℤ) (n : ℕ) (p : QuadraticI3DefectExpr) : QuadraticI3DefectExpr :=
  i3DShift n (i3DAdd (i3DScale a p) (i3DScale b (quadraticC2OmegaExpr p)))

def i3DRawMul (p q : QuadraticI3DefectExpr) : Fin 7→Expr :=
  let c:=fun i j=>Expr.times (p i) (q j)
  ![c 0 0,.plus (c 0 1) (c 1 0),.plus (.plus (c 0 2) (c 1 1)) (c 2 0),
    .plus (.plus (.plus (c 0 3) (c 1 2)) (c 2 1)) (c 3 0),
    .plus (.plus (c 1 3) (c 2 2)) (c 3 1),.plus (c 2 3) (c 3 2),c 3 3]

def i3DMul (p q : QuadraticI3DefectExpr) : QuadraticI3DefectExpr :=
  let c:=i3DRawMul p q
  ![.minus (.minus (c 0) (c 4)) (.coeff 10 (c 6)),.minus (c 1) (c 5),
    .plus (.plus (c 2) (.coeff 10 (c 4))) (.coeff 99 (c 6)),.plus (c 3) (.coeff 10 (c 5))]

variable {R : Type*} [CommRing R]

def i3DRead (t z : R) (p : QuadraticI3DefectExpr) : R :=
  quadraticC2ZRead z (fun j=>IntegerPolyRootReplay.Packing.read t (p j))

theorem i3D_atom_read (t z : R) (p : QuadraticTimeTapes) :
    i3DRead t z (i3DAtom p)=quadraticTapeRead t z p := rfl

theorem i3D_const_read (t z : R) (a : ℤ) : i3DRead t z (i3DConst a)=(a:R) := by
  simp [i3DRead,i3DConst,i3DAtom,quadraticC2ZRead,IntegerPolyRootReplay.Packing.read,IntegerPolyRootReplay.eval]

theorem i3D_add_read (t z : R) (a b : QuadraticI3DefectExpr) :
    i3DRead t z (i3DAdd a b)=i3DRead t z a+i3DRead t z b := by
  simp only [i3DRead,i3DAdd,quadraticC2ZRead,IntegerPolyRootReplay.Packing.read]
  ring

theorem i3D_sub_read (t z : R) (a b : QuadraticI3DefectExpr) :
    i3DRead t z (i3DSub a b)=i3DRead t z a-i3DRead t z b := by
  simp only [i3DRead,i3DSub,quadraticC2ZRead,IntegerPolyRootReplay.Packing.read]
  ring

theorem i3D_scale_read (t z : R) (a : ℤ) (p : QuadraticI3DefectExpr) :
    i3DRead t z (i3DScale a p)=(a:R)*i3DRead t z p := by
  simp only [i3DRead,i3DScale,quadraticC2ZRead,IntegerPolyRootReplay.Packing.read]
  ring

theorem i3D_shift_read (t z : R) (n : ℕ) (p : QuadraticI3DefectExpr) :
    i3DRead t z (i3DShift n p)=t^n*i3DRead t z p := by
  have one : eval (shift [1] n) t=t^n := by
    rw [eval_shift]
    simp [IntegerPolyRootReplay.eval]
  simp only [i3DRead,i3DShift,quadraticC2ZRead,IntegerPolyRootReplay.Packing.read,one]
  ring

theorem i3D_sum4_read (t z : R) (p : Fin 4→QuadraticI3DefectExpr) :
    i3DRead t z (i3DSum4 p)=i3DRead t z (p 0)+i3DRead t z (p 1)+i3DRead t z (p 2)+i3DRead t z (p 3) := by
  simp only [i3DSum4,i3D_add_read]

theorem i3D_affine_read (t z : R) (rel : z^4=10*z^2-1) (a b : ℤ) (n : ℕ) (p : QuadraticI3DefectExpr) :
    i3DRead t z (i3DAffine a b n p)=t^n*((a:R)+(b:R)*(z^3-9*z))*i3DRead t z p := by
  simp only [i3DAffine,i3D_shift_read,i3D_add_read,i3D_scale_read]
  have h : i3DRead t z (quadraticC2OmegaExpr p)=(z^3-9*z)*i3DRead t z p :=
    quadratic_c2_omega_z_read t z p rel
  rw [h]
  ring

private theorem i3D_mul_limb_read (t : R) (a b : QuadraticI3DefectExpr) (j : Fin 4) :
    IntegerPolyRootReplay.Packing.read t (i3DMul a b j)=
      IntegerPolyRootReplay.Packing.read t (quadraticTapeProductExpr
        (fun i=>data (a i)) (fun i=>data (b i)) j) := by
  fin_cases j <;> simp [i3DMul,i3DRawMul,quadraticTapeProductExpr,quadraticRawTapeProduct,
    quadraticTapeLeafProduct,IntegerPolyRootReplay.Packing.read,data_eval]

theorem i3D_mul_read (t z : R) (rel : z^4=10*z^2-1) (a b : QuadraticI3DefectExpr) :
    i3DRead t z (i3DMul a b)=i3DRead t z a*i3DRead t z b := by
  have h:=reduced_product_read t z rel (fun i=>data (a i)) (fun i=>data (b i))
  simpa only [i3DRead,quadraticC2ZRead,quadraticTapeRead,data_eval,i3D_mul_limb_read] using h.symm

def quadraticI3DefectSelectedTape (p : QuadraticI3DefectExpr) (r : ZP) : QuadraticTimeTapes :=
  ![data (p 0),r,data (p 2),data (p 3)]

theorem quadratic_I3_defect_selected_low_read (t z : R) {B n : ℕ} (p : QuadraticI3DefectExpr) (r : ZP)
    (nil : t^n=0) (checked : lowEqualCheck B n (p 1) r=true) :
    quadraticTapeRead t z (quadraticI3DefectSelectedTape p r)=i3DRead t z p := by
  have low : IntegerPolyRootReplay.Packing.read t (p 1)=eval r t :=
    read_of_low_packed t nil checked
  have limb (i : Fin 4) : eval (quadraticI3DefectSelectedTape p r i) t=
      IntegerPolyRootReplay.Packing.read t (p i) := by
    fin_cases i
    · exact data_eval t (p 0)
    · exact low.symm
    · exact data_eval t (p 2)
    · exact data_eval t (p 3)
  simp only [quadraticTapeRead,i3DRead,quadraticC2ZRead,limb]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
