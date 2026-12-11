module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2Row0Read
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! At V=2 the two used moment columns and the first two polar
entries already kill both coordinates of the side-model right
pair. This is independent of numerical coefficient receipts. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2SideZero
open SmallProjectiveCubicCut IntegralWord NormalizedTable
open ArchiveQ0 ArchiveQ0.FrontSlot ArchiveQ0.ExteriorPencil
open ArchiveQ0.ExteriorPencil.NormalizedColumns ArchiveQ0.ExteriorPencil.ReducedDeck
open VerticalCenter2Model VerticalCenter2Cross VerticalCenter2Row0 VerticalCenter2Suffix
open _root_.RKResearch.Certified.PolynomialRankOneConstantColumns (scale)

variable {R : Type*} [CommRing R]

private def col (m : Kernels R) (j : Fin 4) : Vectors R := fun i=>m i j
private def M (a : R) : Kernels R := wordBasis a []
private def T (a : R) : Kernels R := wordBasis a [none]
private def L (a : R) : Kernels R := wordBasis a [some 0]

private def pairForm (k : Kernels R) (p q : Vectors R) : R :=
  ExteriorPencil.contract (fun i j=>k i j*wedge p q i j)

private def scaleVector (s : R) (v : Vectors R) : Vectors R := fun i=>s*v i

private theorem pair_push_e01 (m : Kernels R) (i j : Fin 4) :
    pairPush m e01 i j=wedge (col m 0) (col m 1) i j := by
  simp [pairPush,e01,view,wedge,ExteriorPencil.contract,col]
  ring

private theorem exterior_e01 (m k : Kernels R) :
    exteriorValue m k e01=pairForm k (col m 0) (col m 1) := by
  simp only [exteriorValue,pairForm,pair_push_e01]

private theorem first_polar_read (a : R) (k : Kernels R) :
    (Y a k e01).a=pairForm k (col (T a) 0) (col (T a) 1) := by
  simp only [Y,T,exterior_e01]

private theorem second_polar_read (a : R) (k : Kernels R) :
    (Y a k e01).b=pairForm k (col (M a) 0) (col (T a) 1)+
      pairForm k (col (T a) 0) (col (M a) 1) := by
  simp only [Y,M,T,exteriorPolar,exterior_e01,pairForm,addKernel,col,wedge,ExteriorPencil.contract]
  ring

private theorem strict_column (a : R) (j : Fin 3) :
    col (T a) j.castSucc=(fun i=>col (M a) j.succ i-a*col (M a) j.castSucc i) := by
  funext i
  change (mass ((i.val+1)+j.val+1):R)-a*(mass (i.val+j.val+1):R)=
    (mass (i.val+(j.val+1)+1):R)-a*(mass (i.val+j.val+1):R)
  rw [show (i.val+1)+j.val+1=i.val+(j.val+1)+1 by omega]

/-- Zero-clock columns are L_j=M_j−(j+1)M_{j+1}.
The mass recurrence is used only within its checked slot budget. -/
private theorem zero_clock_column (a : R) (j : Fin 3) (i : Fin 4) :
    col (L a) j.castSucc i=col (M a) j.castSucc i-
      (((j.val+1):ℕ):R)*col (M a) j.succ i := by
  have h := congrArg (fun n : ℕ=>(n:R)) (mass_step (j:=i.val+j.val+1) (by omega))
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at h
  change (((i.val+1):ℕ):R)*1*(mass ((i.val+1)+j.val+1):R)-
    0*(mass (i.val+j.val+1):R)=
    (mass (i.val+j.val+1):R)-(((j.val+1):ℕ):R)*(mass (i.val+(j.val+1)+1):R)
  rw [show (i.val+1)+j.val+1=i.val+j.val+1+1 by omega,
    show i.val+(j.val+1)+1=i.val+j.val+1+1 by omega]
  simp only [mul_one,zero_mul,sub_zero,Nat.cast_add,Nat.cast_one]
  linear_combination -h

private def S (a : R) : Vectors R := fun i=>col (T a) 1 i-a*col (T a) 0 i
private def Lp (a : R) : Vectors R :=
  fun i=>-2*S a i+(1-3*a)*col (T a) 0 i-a^2*col (M a) 0 i

private theorem push_at_two (a : R) (m : Kernels R) :
    push m (rearHop a (2:R))=(fun i=>(8*a^2)*(col m 1 i-a*col m 0 i)) := by
  funext i
  simp [push,dotFour,rearHop,a0,a1,a2,col]
  ring

private theorem push_empty (a : R) :
    push (M a) (rearHop a (2:R))=scaleVector (8*a^2) (col (T a) 0) := by
  funext i
  change push (M a) (rearHop a (2:R)) i=(8*a^2)*col (T a) 0 i
  calc
    _=(8*a^2)*(col (M a) 1 i-a*col (M a) 0 i):=congrFun (push_at_two a (M a)) i
    _=_:=congrArg (fun x : R=>(8*a^2)*x) (congrFun (strict_column a 0) i).symm

private theorem push_strict (a : R) :
    push (T a) (rearHop a (2:R))=scaleVector (8*a^2) (S a) :=
  push_at_two a (T a)

private theorem push_mark (a : R) :
    push (L a) (rearHop a (2:R))=scaleVector (8*a^2) (Lp a) := by
  funext i
  have e0 : col (T a) 0 i=col (M a) 1 i-a*col (M a) 0 i :=
    congrFun (strict_column a 0) i
  have e1 : col (T a) 1 i=col (M a) 2 i-a*col (M a) 1 i :=
    congrFun (strict_column a 1) i
  have n0 : col (L a) 0 i=col (M a) 0 i-1*col (M a) 1 i := by
    have q := zero_clock_column a 0 i
    rw [show (0:Fin 3).castSucc=(0:Fin 4) by decide,
      show (0:Fin 3).succ=(1:Fin 4) by decide] at q
    simpa only [Fin.val_zero,zero_add,Nat.cast_one] using q
  have n1 : col (L a) 1 i=col (M a) 1 i-2*col (M a) 2 i :=
    zero_clock_column a 1 i
  rw [push_at_two]
  simp only [scaleVector,Lp,S]
  linear_combination (8*a^2)*(n1-a*n0+2*e1-(1-a)*e0)

private theorem pair_scale (k : Kernels R) (p q : Vectors R) (s : R) :
    pairForm k (scaleVector s p) (scaleVector s q)=s^2*pairForm k p q := by
  simp only [pairForm,scaleVector,wedge,ExteriorPencil.contract]
  ring

private theorem right_as_form (t m : Kernels R) (v : Vectors R) (k : Kernels R) :
    rightCross t m v k=pairForm k (push t v) (push m v) := by
  simp only [rightCross,pairForm,mul_comm]

private theorem right_zero_of_polar (a u x y : R)
    (ha : (Y a (reducedFrontWedge a u ![x,y,0,0]) e01).a=0)
    (hb : (Y a (reducedFrontWedge a u ![x,y,0,0]) e01).b=0) :
    row0P4 a u (2:R) x y=⟨0,0⟩ := by
  let k:=reducedFrontWedge a u ![x,y,0,0]
  have e : pairForm k (col (T a) 0) (col (T a) 1)=0 :=
    (first_polar_read a k).symm.trans ha
  have f : pairForm k (col (M a) 0) (col (T a) 1)+
      pairForm k (col (T a) 0) (col (M a) 1)=0 :=
    (second_polar_read a k).symm.trans hb
  have m1 : col (M a) 1=(fun i=>col (T a) 0 i+a*col (M a) 0 i) := by
    funext i
    have x0 : col (T a) 0 i=col (M a) 1 i-a*col (M a) 0 i :=
      congrFun (strict_column a 0) i
    linear_combination -x0
  rw [m1] at f
  have z : pairForm k (S a) (col (T a) 0)=0 := by
    simp only [pairForm,ExteriorPencil.contract,wedge,S] at e ⊢
    linear_combination -e
  have num : pairForm k (S a) (Lp a)=0 := by
    simp only [pairForm,ExteriorPencil.contract,wedge,Lp,S] at e f ⊢
    linear_combination -(1-3*a)*e+a^2*f
  change (⟨rightCross (T a) (L a) (rearHop a (2:R)) k,
    rightCross (T a) (M a) (rearHop a (2:R)) k⟩:Pair R)=⟨0,0⟩
  simp only [right_as_form,push_strict,push_mark,push_empty,pair_scale,z,num,mul_zero]

private theorem side_first_two (c d : Segre.Col R) (h : ∀ k,cross c d k=0) (l : Fin 3) :
    (subColumn (scale (columnEntry d l) c) (scale (columnEntry c l) d)).a=0 ∧
      (subColumn (scale (columnEntry d l) c) (scale (columnEntry c l) d)).b=0 := by
  have h01 : c.a*d.b-c.b*d.a=0:=h 0
  have h02 : c.a*d.c-c.c*d.a=0:=h 1
  have h12 : c.b*d.c-c.c*d.b=0:=h 2
  fin_cases l
  · constructor
    · change d.a*c.a-c.a*d.a=0
      ring
    · change d.a*c.b-c.a*d.b=0
      linear_combination -h01
  · constructor
    · change d.b*c.a-c.b*d.a=0
      linear_combination h01
    · change d.b*c.b-c.b*d.b=0
      ring
  · constructor
    · change d.c*c.a-c.c*d.a=0
      linear_combination h02
    · change d.c*c.b-c.c*d.b=0
      linear_combination h12

/-- This is the side-coordinate model pair alone. No claim that
the actual marked fourth pair is zero in the R₂=0 branch is made. -/
theorem side_model_four_zero (a u : R) (clean : u^2=1+2*u) (root : centerTwoCubic u a=0)
    (l : Fin 3) :
    row0P4 a u (2:R) (columnEntry (sideColumn true a u) l)
      (columnEntry (sideColumn false a u) l)=⟨0,0⟩ := by
  let Cside:=sideColumn false a u
  let D:=sideColumn true a u
  let x:=columnEntry D l
  let y:=columnEntry Cside l
  have w (j : Fin 3) : cross Cside D j=0 := by
    have h:=actual_cross_factor (cleanBase u clean) a j
    rw [clean_base_opening,root,zero_mul] at h
    exact h
  have f : Y a (reducedFrontWedge a u ![x,y,0,0]) e01=
      subColumn (scale x Cside) (scale y D) := by
    change Y a (subKernel (scaleKernel x (J a u)) (scaleKernel y (W a u))) e01=_
    rw [Y_sub_left,Y_scale_left,Y_scale_left]
    rfl
  have h:=side_first_two Cside D w l
  apply right_zero_of_polar
  · change (Y a (reducedFrontWedge a u ![x,y,0,0]) e01).a=0
    rw [f]
    exact h.1
  · change (Y a (reducedFrontWedge a u ![x,y,0,0]) e01).b=0
    rw [f]
    exact h.2

/-- The entire shared suffix vanishes when either selected
coordinate pair is zero, regardless of the terminal sequence. -/
theorem shared_suffix_of_zero_pair (a : R) (p : Fin 6→Pair R) (f : ℕ→R)
    (z : p 3=⟨0,0⟩ ∨ p 4=⟨0,0⟩) :
    readSuffix a p f=(fun _=>0) := by
  funext j
  rcases z with h|h
  · simp [readSuffix,suffixWord,h,readTerminal]
  · simp [readSuffix,suffixWord,h,readTerminal]

/-- Any terminal is allowed, including both required signed H/F
tails at all three coordinates. No scalar certificate is assumed. -/
theorem side_model_row0_zero (a u : R) (clean : u^2=1+2*u) (root : centerTwoCubic u a=0)
    (l : Fin 3) (f : ℕ→R) :
    row0Read a (row0Probe a u (columnEntry (sideColumn true a u) l)
      (columnEntry (sideColumn false a u) l) 1) f=0 := by
  let p:=row0Probe a u (columnEntry (sideColumn true a u) l)
    (columnEntry (sideColumn false a u) l) 1
  have b : p 4=⟨0,0⟩:=side_model_four_zero a u clean root l
  change row0Read a p f=0
  rw [row0Read,shared_suffix_of_zero_pair a p f (Or.inr b)]
  simp [finishWord,twoMarks]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2SideZero
