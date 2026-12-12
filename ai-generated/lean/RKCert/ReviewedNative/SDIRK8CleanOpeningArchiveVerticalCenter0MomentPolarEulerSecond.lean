module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0MomentEuler
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0RearWFirst
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0MomentPolarEuler
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! The second right shift of the stock e23 stencil is e03+e12.
The plus sign accounts for differentiating either column of e13.
No negative-index moment is needed at order two. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Euler
open Polynomial SmallProjectiveCubicCut IntegralWord ArchiveQ0 ArchiveQ0.FrontSlot
open ArchiveQ0.ExteriorPencil
open VerticalCenter0Head (zeroE13)
open _root_.RKResearch.Certified.PolynomialRankOneConstantColumns (add)

variable {R : Type*} [CommRing R]

def zeroE03PlusE12 : Kernels R :=
  addKernel (view ![1,0,0,0] ![0,0,0,1]) (view ![0,1,0,0] ![0,0,1,0])

private def rightBracket (m : Kernels R) (p q : Vectors R) (j k : Fin 4) : R :=
  dotFour p (fun i=>m i j)*dotFour q (fun i=>m i k)-
    dotFour q (fun i=>m i j)*dotFour p (fun i=>m i k)

private theorem exterior_second_poles (m : Kernels R) (p q : Vectors R) :
    exteriorValue m (view p q) zeroE03PlusE12=
      rightBracket m p q 0 3+rightBracket m p q 1 2 := by
  simp [zeroE03PlusE12,rightBracket,addKernel,exteriorValue,pairPush,ExteriorPencil.contract,view,wedge,dotFour]
  ring

private noncomputable def secondBracket (f h : Vectors R[X]→ℕ→R[X]) (p q : Vectors R[X])
    (j k : ℕ) : R[X] := f p j*h q k-f q j*h p k

private noncomputable def secondPole (p q : Vectors R[X]) (j k : ℕ) : Segre.Col R[X] :=
  ⟨secondBracket eulerT eulerT p q j k,
    secondBracket eulerM eulerT p q j k+secondBracket eulerT eulerM p q j k,
    secondBracket eulerL eulerT p q j k+secondBracket eulerT eulerL p q j k⟩

private theorem moment_second_pole_read (p q : Vectors R[X]) :
    Y (X:R[X]) (view p q) zeroE03PlusE12=add (secondPole p q 0 3) (secondPole p q 1 2) := by
  obtain ⟨mp0,tp0,lp0⟩:=word_euler_slots p (0:Fin 4)
  obtain ⟨mq0,tq0,lq0⟩:=word_euler_slots q (0:Fin 4)
  obtain ⟨mp1,tp1,lp1⟩:=word_euler_slots p (1:Fin 4)
  obtain ⟨mq1,tq1,lq1⟩:=word_euler_slots q (1:Fin 4)
  obtain ⟨mp2,tp2,lp2⟩:=word_euler_slots p (2:Fin 4)
  obtain ⟨mq2,tq2,lq2⟩:=word_euler_slots q (2:Fin 4)
  obtain ⟨mp3,tp3,lp3⟩:=word_euler_slots p (3:Fin 4)
  obtain ⟨mq3,tq3,lq3⟩:=word_euler_slots q (3:Fin 4)
  have j0 : (0:Fin 4).val=0 := by decide
  have j1 : (1:Fin 4).val=1 := by decide
  have j2 : (2:Fin 4).val=2 := by decide
  have j3 : (3:Fin 4).val=3 := by decide
  apply euler_col_eq
  · change exteriorValue (wordBasis (X:R[X]) [none]) (view p q) zeroE03PlusE12=_
    simp only [exterior_second_poles,rightBracket,secondPole,secondBracket,add,
      tp0,tq0,tp1,tq1,tp2,tq2,tp3,tq3,j0,j1,j2,j3]
  · change exteriorPolar (wordBasis (X:R[X]) []) (wordBasis X [none]) (view p q) zeroE03PlusE12=_
    simp only [exteriorPolar,exterior_second_poles,rightBracket,euler_add_slot,secondPole,secondBracket,add,
      mp0,mq0,mp1,mq1,mp2,mq2,mp3,mq3,tp0,tq0,tp1,tq1,tp2,tq2,tp3,tq3,j0,j1,j2,j3]
    ring
  · change exteriorPolar (wordBasis (X:R[X]) [some 0]) (wordBasis X [none]) (view p q) zeroE03PlusE12=_
    simp only [exteriorPolar,exterior_second_poles,rightBracket,euler_add_slot,secondPole,secondBracket,add,
      lp0,lq0,lp1,lq1,lp2,lq2,lp3,lq3,tp0,tq0,tp1,tq1,tp2,tq2,tp3,tq3,j0,j1,j2,j3]
    ring

private theorem second_polar_euler_of_slots (p q : Vectors R[X]) (hp : EulerHom 3 p) (hq : EulerHom 2 q) :
    let A:=eulerPolar p q 1
    let B:=add (secondPole p q 0 3) (secondPole p q 1 2)
    X*A.a.derivative=13*A.a-B.a ∧
      X*A.b.derivative=12*A.b-B.b ∧
      X*A.c.derivative=13*A.c-B.c := by
  have mp1:=euler_m_shift 3 1 p (by decide) (by decide) hp
  have mp3:=euler_m_shift 3 3 p (by decide) (by decide) hp
  have mq1:=euler_m_shift 2 1 q (by decide) (by decide) hq
  have mq3:=euler_m_shift 2 3 q (by decide) (by decide) hq
  have tp1:=euler_t_shift 3 1 p (by decide) (by decide) hp
  have tp3:=euler_t_shift 3 3 p (by decide) (by decide) hp
  have tq1:=euler_t_shift 2 1 q (by decide) (by decide) hq
  have tq3:=euler_t_shift 2 3 q (by decide) (by decide) hq
  have lp1:=euler_l_shift 3 1 p (by decide) (by decide) hp
  have lp3:=euler_l_shift 3 3 p (by decide) (by decide) hp
  have lq1:=euler_l_shift 2 1 q (by decide) (by decide) hq
  have lq3:=euler_l_shift 2 3 q (by decide) (by decide) hq
  dsimp only
  refine ⟨?_,?_,?_⟩
  · simp only [eulerPolar,eulerBracket,secondPole,secondBracket,add,derivative_sub,derivative_mul]
    linear_combination eulerT q 3*tp1+eulerT p 1*tq3-eulerT p 3*tq1-eulerT q 1*tp3
  · simp only [eulerPolar,eulerBracket,secondPole,secondBracket,add,derivative_add,derivative_sub,derivative_mul]
    linear_combination eulerT q 3*mp1+eulerM p 1*tq3-eulerT p 3*mq1-eulerM q 1*tp3+
      eulerM q 3*tp1+eulerT p 1*mq3-eulerM p 3*tq1-eulerT q 1*mp3
  · simp only [eulerPolar,eulerBracket,secondPole,secondBracket,add,derivative_add,derivative_sub,derivative_mul]
    linear_combination eulerT q 3*lp1+eulerL p 1*tq3-eulerT p 3*lq1-eulerL q 1*tp3+
      eulerL q 3*tp1+eulerT p 1*lq3-eulerL p 3*tq1-eulerT q 1*lp3

/-- The second Euler shift, with separate terms from the first and
second column of the oriented (1,3) bracket. -/
theorem center_zero_Y_euler_polar_second (p q : Vectors R[X]) (hp : EulerHom 3 p) (hq : EulerHom 2 q) :
    let A:=Y (X:R[X]) (view p q) zeroE13
    let B:=Y (X:R[X]) (view p q) zeroE03PlusE12
    X*A.a.derivative=13*A.a-B.a ∧
      X*A.b.derivative=12*A.b-B.b ∧
      X*A.c.derivative=13*A.c-B.c := by
  have a : Y (X:R[X]) (view p q) zeroE13=eulerPolar p q 1 := moment_polar_read p q true
  dsimp only
  rw [a,moment_second_pole_read]
  exact second_polar_euler_of_slots p q hp hq

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Euler
