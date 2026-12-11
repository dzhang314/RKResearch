module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveExteriorMiddleScale
public import RKCert.ReviewedNative.IntegerPolyRootReplay
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! The four exact scalar polynomial weights of the two shared
middle clocks, in the same column and sign order as the raw deck.
No cofactor is evaluated or cancelled in this ring-level proof. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Middle
open IntegralWord SmallProjectiveCubicCut GradedPathHeight.MiddlePencil
open ArchiveQ0 ArchiveQ0.FrontSlot ArchiveQ0.ExteriorPencil
open ArchiveQ0.ExteriorPencil.NormalizedColumns ArchiveQ0.ExteriorPencil.ReducedDeck
open IntegerPolyRootReplay

variable {R : Type*} [CommRing R]

def leftNA : ZP := [0,0,377586850920912331776,-20571989006392208759808,465043721856613504131072,-5677837165497218490961920,40868638063816281783214080,-177897163047601342338846720,461775339585473361527439360,-677005494869983697531043840,493553605372968068038656000,-131803034329221957196185600]
def leftNB : ZP := [0,0,0,0,0,1014953455275412347813888,-26141141452614306032517120,261841063959141863945011200,-1258902787017948614437109760,2994831658127225487941959680,-3157610637008412801132134400,1054424274633775657569484800]

theorem leftN_read (g : R) (r : Fin 4→R) :
    (reducedMiddle g (559:R) (2:R) r true).x=
      IntegerPolyRootReplay.eval leftNA g*r 0+IntegerPolyRootReplay.eval leftNB g*r 2 := by
  simp [reducedMiddle,reducedLeftRead,leftCross,leftPush,reducedRearWedge,
    scaleKernel,subKernel,contract,view,wedge,W,J,baseHop,reducedClock,rearHop,rearHead,
    a0,a1,a2,dotFour,wordBasis,affine,readTerminal,basisMoment,leftNA,leftNB,IntegerPolyRootReplay.eval]
  norm_num [mass,Nat.factorial]
  ring


def leftDA : ZP := [0,53899556464487559168,-3237742811572745978880,81687606222147932246016,-1129411162998991272099840,9377545251273738894458880,-48251899023641785793986560,153216417359901585818419200,-289271099519414292598456320,296202940559942267967897600,-131803034329221957196185600]
def leftDB : ZP := [0,0,0,0,144882007776542559043584,-4354254241692421116395520,52344746764472330188554240,-314631664460067213543997440,998120218275614728877506560,-1578805318504206400566067200,1054424274633775657569484800]

theorem leftD_read (g : R) (r : Fin 4→R) :
    (reducedMiddle g (559:R) (2:R) r true).z=
      IntegerPolyRootReplay.eval leftDA g*r 0+IntegerPolyRootReplay.eval leftDB g*r 2 := by
  simp [reducedMiddle,reducedLeftRead,leftCross,leftPush,reducedRearWedge,
    scaleKernel,subKernel,contract,view,wedge,W,J,baseHop,reducedClock,rearHop,rearHead,
    a0,a1,a2,dotFour,wordBasis,affine,readTerminal,basisMoment,leftDA,leftDB,IntegerPolyRootReplay.eval]
  norm_num [mass,Nat.factorial]
  ring


def rightNA : ZP := [0,0,0,0,-2683011072,88587534336,-1181825433600,8062472355840,-30009454755840,59729317724160,-58143788236800,19387043020800]
def rightNB : ZP := [0,0,0,0,144882007776542559043584,-4788900265022048793526272,63958689411784167947304960,-436824076811548690833408000,1627759339340655834794557440,-3243406400439532405869772800,3160441730454869886920294400,-1054424274633775657569484800]

theorem rightN_read (g : R) (r : Fin 4→R) :
    (reducedMiddle g (559:R) (2:R) r false).x=
      IntegerPolyRootReplay.eval rightNA g*r 0+IntegerPolyRootReplay.eval rightNB g*r 1 := by
  simp [reducedMiddle,reducedRightRead,rightCross,push,reducedFrontWedge,
    scaleKernel,subKernel,contract,view,wedge,W,J,baseHop,reducedClock,rearHop,rearHead,
    a0,a1,a2,dotFour,wordBasis,affine,readTerminal,basisMoment,rightNA,rightNB,IntegerPolyRootReplay.eval]
  norm_num [mass,Nat.factorial]
  ring


def rightDA : ZP := [0,0,0,0,-2683011072,80538501120,-967040040960,5805708410880,-18395725824000,29063223705600,-19387043020800]
def rightDB : ZP := [0,0,0,0,144882007776542559043584,-4354254241692421116395520,52344746764472330188554240,-314631664460067213543997440,998120218275614728877506560,-1578805318504206400566067200,1054424274633775657569484800]

theorem rightD_read (g : R) (r : Fin 4→R) :
    (reducedMiddle g (559:R) (2:R) r false).z=
      IntegerPolyRootReplay.eval rightDA g*r 0+IntegerPolyRootReplay.eval rightDB g*r 1 := by
  simp [reducedMiddle,reducedRightRead,rightCross,push,reducedFrontWedge,
    scaleKernel,subKernel,contract,view,wedge,W,J,baseHop,reducedClock,rearHop,rearHead,
    a0,a1,a2,dotFour,wordBasis,affine,readTerminal,basisMoment,rightDA,rightDB,IntegerPolyRootReplay.eval]
  norm_num [mass,Nat.factorial]
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Middle
