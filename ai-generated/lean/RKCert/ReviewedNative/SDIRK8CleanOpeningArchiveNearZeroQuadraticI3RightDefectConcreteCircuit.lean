module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3RightDefectExpr
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3RightDefectGradeRows
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0PaidBank
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0CommonTargetRead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R1TargetRead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3MiddleLeftWeights
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3MiddleLeftWeights
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! Exact source-backed building blocks for both selected defect
circuits. Fixed heads are affine in omega; the varying head
uses exactly three original paid powers. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open ArchiveQ0 (a0 a1 a2 rearHop rearClock rearHead dotFour)
open ArchiveQ0.FrontSlot (frontForm)
open IntegralWord (mass)

def i3DEPower (n : ℕ) (j : Fin 3) : QuadraticI3DefectExpr :=
  i3DAtom (quadraticTapePrefix n (quadraticW0PaidRemainders ⟨j.val,by omega⟩))

def i3DEAmps (n : ℕ) : Fin 3→QuadraticI3DefectExpr :=
  let d : ℤ:=quadraticW0Den
  let P:=i3DScale (d^2) (i3DEPower n 0)
  let Q:=i3DScale d (i3DEPower n 1)
  let U:=i3DEPower n 2
  ![i3DScale 2 (i3DSub U Q),
    i3DAdd (i3DAdd (i3DScale (-4) U) (i3DScale 10 Q)) (i3DScale (-4) P),
    i3DAdd (i3DAdd (i3DAdd (i3DScale 2 U) (i3DScale (-8) Q)) (i3DScale 10 P)) (i3DConst (-4*d^3))]

def i3DEVHop (n : ℕ) (j : Fin 4) : QuadraticI3DefectExpr :=
  let A:=i3DEAmps n 0
  let B:=i3DEAmps n 1
  let C:=i3DEAmps n 2
  (![i3DShift 3 (i3DScale (-1) A),i3DShift 2 (i3DSub A B),i3DShift 1 (i3DSub B C),C] :
    Fin 4→QuadraticI3DefectExpr) j

def i3DEFixedWeight (s : Fin 3) (j : Fin 4) : ℤ×ℤ×ℕ :=
  (![![(-8,-3,3),(10,5,2),(2,-4,1),(-4,2,0)],
     ![(0,0,0),(8,3,2),(-4,-4,1),(-12,6,0)],
     ![(8,3,2),(-2,-2,1),(-4,2,0),(0,0,0)]] : Fin 3→Fin 4→ℤ×ℤ×ℕ) s j

def i3DEFixed (s : Fin 3) (j : Fin 4) (p : QuadraticI3DefectExpr) : QuadraticI3DefectExpr :=
  let (a,b,k):=i3DEFixedWeight s j
  i3DAffine a b k p

def i3DEQ0 (n : ℕ) : QuadraticI3DefectExpr :=
  i3DAtom (quadraticTapePrefix n quadraticW0R0SmallTape)

def i3DEQDiv (n : ℕ) : QuadraticI3DefectExpr :=
  i3DScale 13 (i3DAtom (quadraticTapePrefix n quadraticW0R1SmallTape))

def i3DEAct (marked : Bool) (i j : Fin 4) (p : QuadraticI3DefectExpr) : QuadraticI3DefectExpr :=
  let f : ℤ:=mass (i.val+j.val+2)
  let e : ℤ:=mass (i.val+j.val+1)
  if marked then i3DScale (((i.val+1:ℕ):ℤ)*f) p
  else i3DSub (i3DScale f p) (i3DShift 1 (i3DScale e p))

def i3DEStrict (n : ℕ) (j : Fin 4) : QuadraticI3DefectExpr :=
  i3DSum4 (fun i=>i3DEAct false i j (i3DEVHop n i))

def i3DEFrozen (n : ℕ) (j : Fin 4) : QuadraticI3DefectExpr :=
  let A:=i3DEAmps n 0
  let B:=i3DEAmps n 1
  let C:=i3DEAmps n 2
  i3DAdd (i3DAdd (i3DShift 2 (i3DScale (-3*(mass (j.val+2):ℤ)) A))
    (i3DShift 1 (i3DScale (2*(mass (1+j.val+2):ℤ)) (i3DSub A B))))
    (i3DScale (mass (2+j.val+2):ℤ) (i3DSub B C))

section Read
variable {R : Type*} [CommRing R]

theorem i3DE_amps_read (t z : R) (n : ℕ) (i : Fin 3) :
    i3DRead t z (i3DEAmps n i)=quadraticI3DefectAmps3 (quadraticW0Den:R)
      (i3DRead t z (i3DEPower n 0)) (i3DRead t z (i3DEPower n 1)) (i3DRead t z (i3DEPower n 2)) i := by
  fin_cases i <;>
    simp [i3DEAmps,i3D_scale_read,i3D_sub_read,i3D_add_read,i3D_const_read,
      quadraticI3DefectAmps3,quadraticScaledHeadA,quadraticScaledHeadB,quadraticScaledHeadHalfC,
      Int.cast_pow,Int.cast_mul,Int.cast_neg] <;> ring

theorem i3DE_vhop_read (t z : R) (n : ℕ) (j : Fin 4) :
    i3DRead t z (i3DEVHop n j)=quadraticI3DefectHop3 t (fun i=>i3DRead t z (i3DEAmps n i)) j := by
  fin_cases j <;> simp [i3DEVHop,quadraticI3DefectHop3,i3D_shift_read,i3D_scale_read,i3D_sub_read] <;> ring

theorem i3DE_fixed_read (t z u : R) (rel : z^4=10*z^2-1)
    (H : QuadraticI3OmegaHeadsFit u (z^3-9*z)) (s : Fin 3) (j : Fin 4) (p : QuadraticI3DefectExpr) :
    i3DRead t z (i3DEFixed s j p)=frontForm t u s j*i3DRead t z p := by
  have hA : a0 t u=t^2*a0 (1:R) u := by simp [a0] <;> ring
  have hB : a1 t u=t*a1 (1:R) u := by simp [a1] <;> ring
  fin_cases s <;> fin_cases j <;>
    simp [i3DEFixed,i3DEFixedWeight,i3D_affine_read t z rel,frontForm,
      rearHop,rearClock,rearHead,hA,hB,H.1,H.2.1,H.2.2] <;> ring

theorem i3DE_q0_read (t z : R) (n : ℕ) :
    i3DRead t z (i3DEQ0 n)=quadraticTapeRead t z (quadraticTapePrefix n quadraticW0R0SmallTape) :=
  i3D_atom_read t z _

theorem i3DE_qdiv_read (t z : R) (n : ℕ) :
    i3DRead t z (i3DEQDiv n)=13*quadraticTapeRead t z (quadraticTapePrefix n quadraticW0R1SmallTape) := by
  simp only [i3DEQDiv,i3D_scale_read,i3D_atom_read,Int.cast_ofNat]

theorem i3DE_act_read (t z : R) (marked : Bool) (i j : Fin 4) (p : QuadraticI3DefectExpr) :
    i3DRead t z (i3DEAct marked i j p)=
      (if marked then quadraticR0ClockMatrix else quadraticR0StrictMatrix t) i j*i3DRead t z p := by
  cases marked <;>
    simp [i3DEAct,quadraticR0ClockMatrix,quadraticR0StrictMatrix,i3D_sub_read,
      i3D_scale_read,i3D_shift_read,Int.cast_mul] <;> ring

theorem i3DE_strict_read (t z : R) (n : ℕ) (j : Fin 4) :
    i3DRead t z (i3DEStrict n j)=quadraticI3DefectStrict3 t (fun i=>i3DRead t z (i3DEAmps n i)) j := by
  simp only [i3DEStrict,i3D_sum4_read,i3DE_act_read,Bool.false_eq_true,ite_false,i3DE_vhop_read,
    quadraticI3DefectStrict3,dotFour]
  ring

theorem i3DE_frozen_read (t z : R) (n : ℕ) (j : Fin 4) :
    i3DRead t z (i3DEFrozen n j)=quadraticI3DefectGrade3 t (fun i=>i3DRead t z (i3DEAmps n i)) j := by
  simp [i3DEFrozen,quadraticI3DefectGrade3,i3D_add_read,i3D_shift_read,i3D_scale_read,i3D_sub_read,
    Int.cast_mul,Int.cast_neg] <;> ring

end Read

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
