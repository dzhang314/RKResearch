module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0SparseRear
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2SideRightZero
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2SideRightZero
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! The exact right pair at V=0 needs only the a,b coordinates
of the e23 polar column. The signed identity uses only the stock
mass recurrence through index eight; no cofactor is evaluated. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Right
open SmallProjectiveCubicCut IntegralWord
open ArchiveQ0 ArchiveQ0.FrontSlot ArchiveQ0.ExteriorPencil
open ArchiveQ0.ExteriorPencil.NormalizedColumns ArchiveQ0.ExteriorPencil.ReducedDeck
open VerticalCenter0Sparse VerticalCenter2SideZero VerticalCenter2Row0

variable {R : Type*} [CommRing R]

private theorem zero_pair_push_e23 (m : Kernels R) (i j : Fin 4) :
    pairPush m e23 i j=wedge (col m 2) (col m 3) i j := by
  simp [pairPush,e23,view,wedge,ExteriorPencil.contract,col]
  ring

private theorem zero_exterior_e23 (m k : Kernels R) :
    exteriorValue m k e23=pairForm k (col m 2) (col m 3) := by
  simp only [exteriorValue,pairForm,zero_pair_push_e23]

private theorem zero_first_polar_read (g : R) (k : Kernels R) :
    (Y g k e23).a=pairForm k (col (T g) 2) (col (T g) 3) := by
  simp only [Y,T,zero_exterior_e23]

private theorem zero_second_polar_read (g : R) (k : Kernels R) :
    (Y g k e23).b=pairForm k (col (M g) 2) (col (T g) 3)+
      pairForm k (col (T g) 2) (col (M g) 3) := by
  simp only [Y,M,T,exteriorPolar,zero_exterior_e23,pairForm,addKernel,col,wedge,ExteriorPencil.contract]
  ring

private theorem zero_mark_col (g : R) (j i : Fin 4) :
    col (L g) j i=(1-(((j.val+1):ℕ):R)*g)*col (M g) j i-
      (((j.val+1):ℕ):R)*col (T g) j i := by
  have h := congrArg (fun n : ℕ=>(n:R)) (mass_step (j:=i.val+j.val+1) (by omega))
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at h
  change (((i.val+1):ℕ):R)*1*(mass ((i.val+1)+j.val+1):R)-
    0*(mass (i.val+j.val+1):R)=
    (1-(((j.val+1):ℕ):R)*g)*(mass (i.val+j.val+1):R)-
      (((j.val+1):ℕ):R)*((mass ((i.val+1)+j.val+1):R)-g*(mass (i.val+j.val+1):R))
  rw [show (i.val+1)+j.val+1=i.val+j.val+1+1 by omega]
  simp only [mul_one,zero_mul,sub_zero,Nat.cast_add,Nat.cast_one]
  linear_combination -h

private theorem zero_base_col_three (g : R) :
    col (M g) 3=(fun i=>col (T g) 2 i+g*col (M g) 2 i) := by
  funext i
  have e := congrFun (strict_column g (2:Fin 3)) i
  change col (T g) 2 i=col (M g) 3 i-g*col (M g) 2 i at e
  linear_combination -e

private def zeroS (g : R) : Vectors R := fun i=>col (T g) 3 i-g*col (T g) 2 i
private def zeroL (g : R) : Vectors R :=
  fun i=>-4*zeroS g i+(1-5*g)*col (T g) 2 i-g^2*col (M g) 2 i

private theorem zero_push (g : R) (m : Kernels R) :
    push m (rearHop g (0:R))=(fun i=>(-4:R)*(col m 3 i-g*col m 2 i)) := by
  funext i
  simp [push,dotFour,rearHop,a0,a1,a2,col]
  ring

private theorem zero_push_empty (g : R) :
    push (M g) (rearHop g (0:R))=scaleVector (-4:R) (col (T g) 2) := by
  rw [zero_push]
  funext i
  change (-4:R)*(col (M g) 3 i-g*col (M g) 2 i)=(-4:R)*col (T g) 2 i
  rw [zero_base_col_three]
  ring

private theorem zero_push_strict (g : R) :
    push (T g) (rearHop g (0:R))=scaleVector (-4:R) (zeroS g) := zero_push g (T g)

private theorem zero_push_mark (g : R) :
    push (L g) (rearHop g (0:R))=scaleVector (-4:R) (zeroL g) := by
  rw [zero_push]
  funext i
  have l2 : col (L g) 2 i=(1-3*g)*col (M g) 2 i-3*col (T g) 2 i := by
    simpa only [show (2:Fin 4).val+1=3 by decide,Nat.cast_ofNat] using zero_mark_col g 2 i
  have l3 : col (L g) 3 i=(1-4*g)*col (M g) 3 i-4*col (T g) 3 i := by
    simpa only [show (3:Fin 4).val+1=4 by decide,Nat.cast_ofNat] using zero_mark_col g 3 i
  change (-4:R)*(col (L g) 3 i-g*col (L g) 2 i)=(-4:R)*zeroL g i
  rw [l2,l3,zero_base_col_three]
  simp only [zeroL,zeroS]
  ring

private theorem zero_pair_z (g : R) (k : Kernels R) :
    pairForm k (zeroS g) (col (T g) 2)=-(Y g k e23).a := by
  rw [zero_first_polar_read]
  simp only [pairForm,zeroS,ExteriorPencil.contract,wedge]
  ring

private theorem zero_pair_x (g : R) (k : Kernels R) :
    pairForm k (zeroS g) (zeroL g)=(1-5*g)*(-(Y g k e23).a)+g^2*(Y g k e23).b := by
  rw [zero_first_polar_read,zero_second_polar_read,zero_base_col_three]
  simp only [pairForm,zeroS,zeroL,ExteriorPencil.contract,wedge]
  ring

omit [CommRing R] in
private theorem right_pair_eq (p q : Pair R) (hx : p.x=q.x) (hz : p.z=q.z) : p=q := by
  cases p
  cases q
  simp_all

/-- In the stock signs, z=-16Y.a and x=(1−5g)z+16g²Y.b. -/
theorem center_zero_fourth_pair_read (g u x y : R) :
    let k:=reducedFrontWedge g u ![x,y,0,0]
    let A:=Y g k e23
    let z:= -(16:R)*A.a
    row0P4 g u (0:R) x y=⟨(1-5*g)*z+16*g^2*A.b,z⟩ := by
  let k:=reducedFrontWedge g u ![x,y,0,0]
  let A:=Y g k e23
  apply right_pair_eq
  · change rightCross (T g) (L g) (rearHop g (0:R)) k=(1-5*g)*(-(16:R)*A.a)+16*g^2*A.b
    simp only [right_as_form,zero_push_strict,zero_push_mark,pair_scale,zero_pair_x,A]
    ring
  · change rightCross (T g) (M g) (rearHop g (0:R)) k=-(16:R)*A.a
    simp only [right_as_form,zero_push_strict,zero_push_empty,pair_scale,zero_pair_z,A]
    ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Right
