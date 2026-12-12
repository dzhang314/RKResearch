module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1A01StencilRear
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1SparseRear
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0MomentEuler
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0MomentPolarEuler
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! The literal first Euler window for the two center-one rear slots.
The second lowering repeats right slot 1 and vanishes also in the
mixed polars. The first lowering is exactly the signed e02 read. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
open Polynomial SmallProjectiveCubicCut IntegralWord ArchiveQ0 ArchiveQ0.FrontSlot
open ArchiveQ0.ExteriorPencil
open VerticalCenter0Euler (EulerHom eulerM eulerT eulerL euler_m_shift
  euler_t_shift euler_l_shift word_euler_slots euler_add_slot)

variable {R : Type*} [CommRing R]

private def firstSlot (lower : Bool) : Fin 4 := if lower then 0 else 1

private def firstWindow (lower : Bool) : Kernels R := if lower then oneE02 else e12

private theorem window_value (lower : Bool) (m : Kernels R) (p q : Vectors R) :
    exteriorValue m (view p q) (firstWindow lower)=
      dotFour p (fun i=>m i (firstSlot lower))*dotFour q (fun i=>m i 2)-
        dotFour q (fun i=>m i (firstSlot lower))*dotFour p (fun i=>m i 2) := by
  cases lower <;>
    simp [firstSlot,firstWindow,oneE02,e12,exteriorValue,pairPush,
      ExteriorPencil.contract,view,wedge,dotFour] <;> ring

private noncomputable def e12Bracket (f h : Vectors R[X]→ℕ→R[X])
    (p q : Vectors R[X]) (j : ℕ) : R[X] :=
  f p j*h q 2-f q j*h p 2

private noncomputable def e12Polar (p q : Vectors R[X]) (j : ℕ) : Segre.Col R[X] :=
  ⟨e12Bracket eulerT eulerT p q j,
    e12Bracket eulerM eulerT p q j+e12Bracket eulerT eulerM p q j,
    e12Bracket eulerL eulerT p q j+e12Bracket eulerT eulerL p q j⟩

omit [CommRing R] in
private theorem col_eq (p q : Segre.Col R) (a : p.a=q.a) (b : p.b=q.b) (c : p.c=q.c) :
    p=q := by
  cases p
  cases q
  simp_all

private theorem window_read (p q : Vectors R[X]) (lower : Bool) :
    Y (X:R[X]) (view p q) (firstWindow lower)=e12Polar p q (firstSlot lower).val := by
  obtain ⟨mp,tp,lp⟩:=word_euler_slots p (firstSlot lower)
  obtain ⟨mq,tq,lq⟩:=word_euler_slots q (firstSlot lower)
  obtain ⟨mp2,tp2,lp2⟩:=word_euler_slots p (2:Fin 4)
  obtain ⟨mq2,tq2,lq2⟩:=word_euler_slots q (2:Fin 4)
  have two : (2:Fin 4).val=2 := by decide
  apply col_eq
  · change exteriorValue (wordBasis (X:R[X]) [none]) (view p q) (firstWindow lower)=_
    simp only [window_value,tp,tq,tp2,tq2,two,e12Polar,e12Bracket]
  · change exteriorPolar (wordBasis (X:R[X]) []) (wordBasis X [none]) (view p q)
      (firstWindow lower)=_
    simp only [exteriorPolar,window_value,euler_add_slot,mp,tp,mq,tq,mp2,tp2,mq2,tq2,
      two,e12Polar,e12Bracket]
    ring
  · change exteriorPolar (wordBasis (X:R[X]) [some 0]) (wordBasis X [none]) (view p q)
      (firstWindow lower)=_
    simp only [exteriorPolar,window_value,euler_add_slot,lp,tp,lq,tq,lp2,tp2,lq2,tq2,
      two,e12Polar,e12Bracket]
    ring

private theorem window_euler (p q : Vectors R[X]) (hp : EulerHom 3 p) (hq : EulerHom 2 q) :
    let A:=e12Polar p q 1
    let B:=e12Polar p q 0
    X*A.a.derivative=12*A.a-B.a ∧
      X*A.b.derivative=11*A.b-B.b ∧
      X*A.c.derivative=12*A.c-B.c := by
  -- All source right indices are 1 or 2, so their reductions are 0 or 1.
  -- The T and L recurrences only call M up to 3, within the literal mass cap.
  have tp1:=euler_t_shift 3 1 p (by decide) (by decide) hp
  have tp2:=euler_t_shift 3 2 p (by decide) (by decide) hp
  have tq1:=euler_t_shift 2 1 q (by decide) (by decide) hq
  have tq2:=euler_t_shift 2 2 q (by decide) (by decide) hq
  have mp1:=euler_m_shift 3 1 p (by decide) (by decide) hp
  have mp2:=euler_m_shift 3 2 p (by decide) (by decide) hp
  have mq1:=euler_m_shift 2 1 q (by decide) (by decide) hq
  have mq2:=euler_m_shift 2 2 q (by decide) (by decide) hq
  have lp1:=euler_l_shift 3 1 p (by decide) (by decide) hp
  have lp2:=euler_l_shift 3 2 p (by decide) (by decide) hp
  have lq1:=euler_l_shift 2 1 q (by decide) (by decide) hq
  have lq2:=euler_l_shift 2 2 q (by decide) (by decide) hq
  dsimp only
  refine ⟨?_,?_,?_⟩
  · simp only [e12Polar,e12Bracket,derivative_sub,derivative_mul]
    linear_combination eulerT q 2*tp1+eulerT p 1*tq2-eulerT p 2*tq1-eulerT q 1*tp2
  · simp only [e12Polar,e12Bracket,derivative_add,derivative_sub,derivative_mul]
    linear_combination eulerT q 2*mp1+eulerM p 1*tq2-eulerT p 2*mq1-eulerM q 1*tp2+
      eulerM q 2*tp1+eulerT p 1*mq2-eulerM p 2*tq1-eulerT q 1*mp2
  · simp only [e12Polar,e12Bracket,derivative_add,derivative_sub,derivative_mul]
    linear_combination eulerT q 2*lp1+eulerL p 1*tq2-eulerT p 2*lq1-eulerL q 1*tp2+
      eulerL q 2*tp1+eulerT p 1*lq2-eulerL p 2*tq1-eulerT q 1*lp2

/-- Euler on the actual oriented e12 stencil. There is no
negative-index term and no cancellation by the diagonal. -/
theorem center_one_Y_euler_polar (p q : Vectors R[X]) (hp : EulerHom 3 p) (hq : EulerHom 2 q) :
    let A:=Y (X:R[X]) (view p q) e12
    let B:=Y (X:R[X]) (view p q) oneE02
    X*A.a.derivative=12*A.a-B.a ∧
      X*A.b.derivative=11*A.b-B.b ∧
      X*A.c.derivative=12*A.c-B.c := by
  have a : Y (X:R[X]) (view p q) e12=e12Polar p q 1 := window_read p q false
  have b : Y (X:R[X]) (view p q) oneE02=e12Polar p q 0 := window_read p q true
  dsimp only
  rw [a,b]
  exact window_euler p q hp hq

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
