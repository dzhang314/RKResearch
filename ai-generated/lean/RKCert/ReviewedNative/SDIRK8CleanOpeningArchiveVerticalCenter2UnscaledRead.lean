module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2Unscaled
public import RKCert.ReviewedNative.IntegerQuadraticAffineWord
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Six literal Horner coefficient reads in the integral quadratic
basis. The sparse e01 slot is unfolded before ring normalization.
No scalar value reduction in a quotient model is used. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Cross
open SmallProjectiveCubicCut GradedPathHeight.MiddlePencil IntegralWord
open ArchiveQ0 ArchiveQ0.FrontSlot ArchiveQ0.ExteriorPencil ArchiveQ0.ExteriorPencil.NormalizedColumns
open NormalizedTable IntegerPolyRootReplay IntegerPolyRootReplay.QuadraticAffine

def baseOpening : Base := 1+Zsqrtd.sqrtd

def rightFlag (i : Fin 2) : Bool := decide (i.val=1)

def sideData : Fin 2→Fin 3→QL :=
  ![![([-75264,1505280,-9031680,0,171601920,-541900800,541900800],[75264,-2257920,27095040,-162570240,514805760,-812851200,541900800]),([-752640,11289600,-36126720,-126443520,812851200,-1083801600],[752640,-18063360,162570240,-686407680,1354752000,-1083801600]),([-526848,7526400,-22579200,-72253440,424488960,-541900800],[526848,-12042240,101606400,-397393920,713502720,-541900800])],
    ![([903168,-13547520,97090560,-632217600,4109414400,-13547520000,18424627200],[-602112,7526400,-18063360,-270950400,2727567360,-9483264000,13005619200]),([9031680,-94832640,451584000,-3124961280,17882726400,-36849254400],[-6021120,49674240,36126720,-1896652800,12463718400,-26011238400]),([6322176,-63221760,282240000,-1788272640,9230376960,-18424627200],[-4214784,33116160,22579200,-1083801600,6430556160,-13005619200])]]


private theorem symbolic_side_entry_read {R : Type*} [CommRing R] (g t : R) (p2 : t^2=2)
    (i : Fin 2) (j : Fin 3) :
    columnEntry (sideColumn (rightFlag i) g (1+t)) j=
      IntegerPolyRootReplay.eval (sideData i j).1 g+t*IntegerPolyRootReplay.eval (sideData i j).2 g := by
  have p3 : t^3=2*t := by linear_combination t*p2
  have p4 : t^4=4 := by linear_combination (t^2+2)*p2
  have p5 : t^5=4*t := by linear_combination (t^3+2*t)*p2
  have p6 : t^6=8 := by linear_combination (t^4+2*t^2+4)*p2
  fin_cases i <;> fin_cases j <;>
    simp [columnEntry,sideColumn,rightFlag,Y,e01,exteriorValue,exteriorPolar,addKernel,
      contract,pairPush,view,wedge,J,W,scaleKernel,baseHop,reducedClock,rearHop,rearHead,a0,a1,a2,
      wordBasis,readTerminal,affine,basisMoment,sideData,IntegerPolyRootReplay.eval]
  all_goals norm_num [mass,Nat.factorial]
  all_goals ring_nf
  all_goals rw [p6,p5,p4,p3,p2]
  all_goals ring

theorem actual_side_entry_read {R : Type*} [CommRing R] (f : Base→+*R) (x : R) (i : Fin 2) (j : Fin 3) :
    columnEntry (sideColumn (rightFlag i) x (f baseOpening)) j=semRead f x (sideData i j) := by
  have e : (f (Zsqrtd.sqrtd:Base))^2=2 := by
    simpa only [map_pow,map_ofNat] using congrArg f (show (Zsqrtd.sqrtd:Base)^2=2 by decide)
  simpa only [baseOpening,map_add,map_one,semRead] using symbolic_side_entry_read x _ e i j

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Cross
