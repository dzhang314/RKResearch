module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0MomentEuler
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0RearWFirst
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0SparseRear
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2MomentPush
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! Euler on the two read columns (2,3): imposing a lower shift
on the second column yields a repeated column, including in the
polar terms. Only the first shift, from 2 to 1, survives. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Euler
open Polynomial SmallProjectiveCubicCut IntegralWord ArchiveQ0 ArchiveQ0.FrontSlot
open ArchiveQ0.ExteriorPencil
open VerticalCenter2Projected VerticalCenter0Sparse
open VerticalCenter0Head (zeroE13)

variable {R : Type*} [CommRing R]

private def poleIndex (e : Bool) : Fin 4 := if e then 1 else 2
private def poleKernel (e : Bool) : Kernels R := if e then zeroE13 else e23

private theorem exterior_pole (e : Bool) (m : Kernels R) (p q : Vectors R) :
    exteriorValue m (view p q) (poleKernel e)=
      dotFour p (fun i=>m i (poleIndex e))*dotFour q (fun i=>m i 3)-
        dotFour q (fun i=>m i (poleIndex e))*dotFour p (fun i=>m i 3) := by
  cases e <;>
    simp [poleKernel,poleIndex,zeroE13,e23,exteriorValue,pairPush,ExteriorPencil.contract,
      view,wedge,dotFour] <;> ring

private theorem euler_add_slot (m n : Kernels R) (p : Vectors R) (j : Fin 4) :
    dotFour p (fun i=>addKernel m n i j)=
      dotFour p (fun i=>m i j)+dotFour p (fun i=>n i j) := by
  simp only [dotFour,addKernel]
  ring

private theorem word_euler_slots (p : Vectors R[X]) (j : Fin 4) :
    dotFour p (fun i=>wordBasis (X:R[X]) [] i j)=eulerM p j.val ∧
      dotFour p (fun i=>wordBasis (X:R[X]) [none] i j)=eulerT p j.val ∧
      dotFour p (fun i=>wordBasis (X:R[X]) [some 0] i j)=eulerL p j.val := by
  refine ⟨?_,?_,?_⟩
  · simp only [empty_col,momentCol,eulerM]
  · simp only [hop_col,momentCol,dotFour,eulerT,eulerM]
    ring
  · simp only [zero_mark_col,momentCol,dotFour,eulerL,eulerM]
    ring

private noncomputable def eulerBracket (f h : Vectors R[X]→ℕ→R[X]) (p q : Vectors R[X]) (j : ℕ) : R[X] :=
  f p j*h q 3-f q j*h p 3

private noncomputable def eulerPolar (p q : Vectors R[X]) (j : ℕ) : Segre.Col R[X] :=
  ⟨eulerBracket eulerT eulerT p q j,
    eulerBracket eulerM eulerT p q j+eulerBracket eulerT eulerM p q j,
    eulerBracket eulerL eulerT p q j+eulerBracket eulerT eulerL p q j⟩

omit [CommRing R] in
private theorem euler_col_eq (p q : Segre.Col R) (a : p.a=q.a) (b : p.b=q.b) (c : p.c=q.c) :
    p=q := by
  cases p
  cases q
  simp_all

private theorem moment_polar_read (p q : Vectors R[X]) (e : Bool) :
    Y (X:R[X]) (view p q) (poleKernel e)=eulerPolar p q (poleIndex e).val := by
  obtain ⟨mp,tp,lp⟩:=word_euler_slots p (poleIndex e)
  obtain ⟨mq,tq,lq⟩:=word_euler_slots q (poleIndex e)
  obtain ⟨mp3,tp3,lp3⟩:=word_euler_slots p (3:Fin 4)
  obtain ⟨mq3,tq3,lq3⟩:=word_euler_slots q (3:Fin 4)
  have three : (3:Fin 4).val=3 := by decide
  apply euler_col_eq
  · change exteriorValue (wordBasis (X:R[X]) [none]) (view p q) (poleKernel e)=_
    simp only [exterior_pole,tp,tq,tp3,tq3,three,eulerPolar,eulerBracket]
  · change exteriorPolar (wordBasis (X:R[X]) []) (wordBasis X [none]) (view p q) (poleKernel e)=_
    simp only [exteriorPolar,exterior_pole,euler_add_slot,mp,tp,mq,tq,mp3,tp3,mq3,tq3,
      three,eulerPolar,eulerBracket]
    ring
  · change exteriorPolar (wordBasis (X:R[X]) [some 0]) (wordBasis X [none]) (view p q) (poleKernel e)=_
    simp only [exteriorPolar,exterior_pole,euler_add_slot,lp,tp,lq,tq,lp3,tp3,lq3,tq3,
      three,eulerPolar,eulerBracket]
    ring

private theorem polar_euler_of_slots (p q : Vectors R[X]) (hp : EulerHom 3 p) (hq : EulerHom 2 q) :
    let A:=eulerPolar p q 2
    let B:=eulerPolar p q 1
    X*A.a.derivative=14*A.a-B.a ∧
      X*A.b.derivative=13*A.b-B.b ∧
      X*A.c.derivative=14*A.c-B.c := by
  have tp2:=euler_t_shift 3 2 p (by decide) (by decide) hp
  have tp3:=euler_t_shift 3 3 p (by decide) (by decide) hp
  have tq2:=euler_t_shift 2 2 q (by decide) (by decide) hq
  have tq3:=euler_t_shift 2 3 q (by decide) (by decide) hq
  have mp2:=euler_m_shift 3 2 p (by decide) (by decide) hp
  have mp3:=euler_m_shift 3 3 p (by decide) (by decide) hp
  have mq2:=euler_m_shift 2 2 q (by decide) (by decide) hq
  have mq3:=euler_m_shift 2 3 q (by decide) (by decide) hq
  have lp2:=euler_l_shift 3 2 p (by decide) (by decide) hp
  have lp3:=euler_l_shift 3 3 p (by decide) (by decide) hp
  have lq2:=euler_l_shift 2 2 q (by decide) (by decide) hq
  have lq3:=euler_l_shift 2 3 q (by decide) (by decide) hq
  dsimp only
  refine ⟨?_,?_,?_⟩
  · simp only [eulerPolar,eulerBracket,derivative_sub,derivative_mul]
    linear_combination eulerT q 3*tp2+eulerT p 2*tq3-eulerT p 3*tq2-eulerT q 2*tp3
  · simp only [eulerPolar,eulerBracket,derivative_add,derivative_sub,derivative_mul]
    linear_combination eulerT q 3*mp2+eulerM p 2*tq3-eulerT p 3*mq2-eulerM q 2*tp3+
      eulerM q 3*tp2+eulerT p 2*mq3-eulerM p 3*tq2-eulerT q 2*mp3
  · simp only [eulerPolar,eulerBracket,derivative_add,derivative_sub,derivative_mul]
    linear_combination eulerT q 3*lp2+eulerL p 2*tq3-eulerT p 3*lq2-eulerL q 2*tp3+
      eulerL q 3*tp2+eulerT p 2*lq3-eulerL p 3*tq2-eulerT q 2*lp3

/-- The shared diagonal action (14,13,14) at the three stock
exterior reads. The entire identity lives over polynomial rings. -/
theorem center_zero_Y_euler_polar (p q : Vectors R[X]) (hp : EulerHom 3 p) (hq : EulerHom 2 q) :
    let A:=Y (X:R[X]) (view p q) e23
    let B:=Y (X:R[X]) (view p q) zeroE13
    X*A.a.derivative=14*A.a-B.a ∧
      X*A.b.derivative=13*A.b-B.b ∧
      X*A.c.derivative=14*A.c-B.c := by
  have a : Y (X:R[X]) (view p q) e23=eulerPolar p q 2 := moment_polar_read p q false
  have b : Y (X:R[X]) (view p q) zeroE13=eulerPolar p q 1 := moment_polar_read p q true
  dsimp only
  rw [a,b]
  exact polar_euler_of_slots p q hp hq

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Euler
