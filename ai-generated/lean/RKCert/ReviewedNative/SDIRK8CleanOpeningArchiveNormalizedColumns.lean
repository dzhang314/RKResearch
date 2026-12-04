module

public import RKCert.ReviewedNative.PolynomialFourColumnGuard
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveExteriorPencil
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

@[expose] public section

/-! The normalized columns follow by evaluating the exterior
pencil at the four unit corners after translating both clocks.
The reflected rear-slot equality remains an explicit premise. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.ArchiveQ0.ExteriorPencil.NormalizedColumns
open SmallProjectiveCubicCut
open _root_.RKResearch.Certified.PolynomialRankOneConstantColumns
open _root_.RKResearch.Certified.PolynomialFourColumnGuard

variable {R : Type*} [CommRing R]

def scaleKernel (s : R) (p : Kernels R) : Kernels R := fun i j=>s*p i j
def subKernel (p q : Kernels R) : Kernels R := fun i j=>p i j-q i j
def subColumn (p q : Segre.Col R) : Segre.Col R := ⟨p.a-q.a,p.b-q.b,p.c-q.c⟩

private theorem value_scale_left (m p q : Kernels R) (s : R) :
    exteriorValue m (scaleKernel s p) q=s*exteriorValue m p q := by
  unfold exteriorValue scaleKernel contract
  ring

private theorem value_sub_left (m p q r : Kernels R) :
    exteriorValue m (subKernel p q) r=exteriorValue m p r-exteriorValue m q r := by
  unfold exteriorValue subKernel contract
  ring

private theorem push_scale (m q : Kernels R) (s : R) (i j : Fin 4) :
    pairPush m (scaleKernel s q) i j=s*pairPush m q i j := by
  unfold pairPush scaleKernel contract
  ring

private theorem push_sub (m q r : Kernels R) (i j : Fin 4) :
    pairPush m (subKernel q r) i j=pairPush m q i j-pairPush m r i j := by
  unfold pairPush subKernel contract
  ring

private theorem value_scale_right (m p q : Kernels R) (s : R) :
    exteriorValue m p (scaleKernel s q)=s*exteriorValue m p q := by
  simp only [exteriorValue,push_scale,contract]
  ring

private theorem value_sub_right (m p q r : Kernels R) :
    exteriorValue m p (subKernel q r)=exteriorValue m p q-exteriorValue m p r := by
  simp only [exteriorValue,push_sub,contract]
  ring

theorem Y_scale_left (g s : R) (p q : Kernels R) :
    Y g (scaleKernel s p) q=scale s (Y g p q) := by
  simp only [Y,exteriorPolar,value_scale_left,scale,mul_sub]

theorem Y_scale_right (g s : R) (p q : Kernels R) :
    Y g p (scaleKernel s q)=scale s (Y g p q) := by
  simp only [Y,exteriorPolar,value_scale_right,scale,mul_sub]

theorem Y_sub_left (g : R) (p q r : Kernels R) :
    Y g (subKernel p q) r=subColumn (Y g p r) (Y g q r) := by
  simp only [Y,exteriorPolar,value_sub_left,subColumn]
  congr 1 <;> ring

theorem Y_sub_right (g : R) (p q r : Kernels R) :
    Y g p (subKernel q r)=subColumn (Y g p q) (Y g p r) := by
  simp only [Y,exteriorPolar,value_sub_right,subColumn]
  congr 1 <;> ring

def baseHop (g : R) : Vectors R := ![-g^3,3*g^2,-3*g,1]
def reducedClock (g x : R) : Vectors R := ![g^2*(x-1),g*(3-2*x),x-2,0]
def W (g x : R) : Kernels R := view (rearHop g x) (rearHead g x)
def J (g x : R) : Kernels R := scaleKernel 4 (view (baseHop g) (reducedClock g x))

/-- Both ends use the same polynomial exterior identity before
any substitution of physical clocks or choice of coefficient field. -/
theorem shifted_exterior (g x s : R) :
    view (shiftedForms g x (cut g x+s) false) (shiftedForms g x (cut g x+s) true)=
      subKernel (scaleKernel (g*rearGuard x) (J g x)) (scaleKernel s (W g x)) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [view,shiftedForms,wedge,subKernel,scaleKernel,J,W,baseHop,reducedClock,
      cut,rearHead,rearHop,rearClock,a0,a1,a2,rearGuard] <;> ring

def columnValue (c : Fin 4→Segre.Col R) (s t : R) : Segre.Col R :=
  add (add (add (c 0) (scale s (c 1))) (scale t (c 2))) (scale (s*t) (c 3))

private theorem value_shift (a d s t : R) (c : Fin 4→Segre.Col R) :
    columnValue (shift a d c) s t=columnValue c (a+s) (d+t) := by
  simp [columnValue,shift,add,scale]
  exact ⟨by ring,by ring,by ring⟩

private theorem reconstruct_columns (c : Fin 4→Segre.Col R) :
    c = ![columnValue c 0 0,
      subColumn (columnValue c 1 0) (columnValue c 0 0),
      subColumn (columnValue c 0 1) (columnValue c 0 0),
      add (subColumn (subColumn (columnValue c 1 1) (columnValue c 1 0)) (columnValue c 0 1))
        (columnValue c 0 0)] := by
  funext i
  fin_cases i <;> simp [columnValue,subColumn,add,scale]
  have hext (x y : Segre.Col R) (ha : x.a=y.a) (hb : x.b=y.b) (hc : x.c=y.c) : x=y := by
    cases x
    cases y
    simp_all
  apply hext <;> ring

private theorem columns_by_value (a b : Fin 4→Segre.Col R)
    (h : ∀s t,columnValue a s t=columnValue b s t) : a=b := by
  rw [reconstruct_columns a,reconstruct_columns b]
  simp only [h]

def archiveColumns (g u v : R) : Fin 4→Segre.Col R :=
  let r:=archiveBilinearRows g u v
  ![Segre.get Bi.zz (r 0) (r 1) (r 2),Segre.get Bi.xz (r 0) (r 1) (r 2),
    Segre.get Bi.zx (r 0) (r 1) (r 2),Segre.get Bi.xx (r 0) (r 1) (r 2)]

private theorem value_archive (g u v a d : R) :
    columnValue (archiveColumns g u v) a d=archivedValues g u v a d := by
  simp [columnValue,archiveColumns,archivedValues,Segre.get,Bi.eval,add,scale]
  exact ⟨by ring,by ring,by ring⟩

def normalized (g u v : R) : Fin 4→Segre.Col R :=
  ![Y g (J g u) (J g v),scale (-1) (Y g (W g u) (J g v)),
    scale (-1) (Y g (J g u) (W g v)),Y g (W g u) (W g v)]

private theorem normalized_value (g u v s t : R) (rear : RearSlots g u v) :
    archivedValues g u v (cut g u+s) (cut g v+t)=
      columnValue (guardColumns g (rearGuard u) (rearGuard v) (normalized g u v)) s t := by
  rw [archived_values_Y g u v _ _ rear,shifted_exterior g u s,shifted_exterior g v t]
  simp [Y_sub_left,Y_sub_right,Y_scale_left,Y_scale_right,subColumn,normalized,
    columnValue,guardColumns,add,scale]
  exact ⟨by ring,by ring,by ring⟩

/-- The exact four shifted calibration columns have the displayed
factors; the normalized columns retain their original signs. -/
theorem archive_normalized_columns (g u v : R) (rear : RearSlots g u v) :
    shift (cut g u) (cut g v) (archiveColumns g u v)=
      guardColumns g (rearGuard u) (rearGuard v) (normalized g u v) := by
  apply columns_by_value
  intro s t
  rw [value_shift,value_archive]
  exact normalized_value g u v s t rear

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.ArchiveQ0.ExteriorPencil.NormalizedColumns
