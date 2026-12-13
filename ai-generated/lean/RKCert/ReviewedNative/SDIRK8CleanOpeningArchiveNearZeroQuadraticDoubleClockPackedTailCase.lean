module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockPackedTailSignsFit

@[expose] public section

/-! A fixed generated certificate file needs only six new
integers per sign. All original atom witnesses remain in
their already checked source modules. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

structure QuadraticDoublePackedTailCase where
  x : ℤ
  y : ℤ
  seed : ℤ
  row : ℤ
  mid : ℤ
  out : ℤ

def quadraticDoublePackedTailCaseValues (c : QuadraticDoublePackedTailCase) : List ℤ :=
  [c.row,c.mid,(quadraticDoublePackedQ16OneCells.getD 2 ⟨0,0,0⟩).atom]

structure QuadraticDoublePackedTailCaseFit (a b : ℤ) (c : QuadraticDoublePackedTailCase) : Prop where
  x : quadraticDoubleZeroImageX a b (quadraticDoublePackedRadix:ℤ)%
    (quadraticDoublePackedModulus:ℤ)=c.x
  y : quadraticDoubleZeroImageY a b (quadraticDoublePackedRadix:ℤ)%
    (quadraticDoublePackedModulus:ℤ)=c.y
  seed : (2*quadraticDoublePackedSeedOneP+c.x*quadraticDoublePackedSeedOneQ+
    c.y*quadraticDoublePackedQ18Pilot)%(quadraticDoublePackedModulus:ℤ)=c.seed
  row : QuadraticDoublePackedRowHopsFit c.x 0 2 quadraticDoublePackedQ16OneCells
    (quadraticDoublePackedTailCaseValues c)
  outer : (quadraticDoublePackedRowHead 0
      (quadraticDoublePackedRowRetarget quadraticDoublePackedQ16OneCells (quadraticDoublePackedTailCaseValues c))+
      c.y*c.seed)%(quadraticDoublePackedModulus:ℤ)=c.out

theorem quadratic_double_packed_tail_case_read (a b : ℤ) (c : QuadraticDoublePackedTailCase)
    (f : QuadraticDoublePackedTailCaseFit a b c) :
    quadraticDoubleZeroImageTail (a:QuadraticDoublePackedRing) (b:QuadraticDoublePackedRing)
      quadraticDoublePackedTime=(c.out:QuadraticDoublePackedRing) :=
  quadratic_double_packed_q16_tail_of_retarget a b c.x c.y c.seed c.out
    (quadraticDoublePackedTailCaseValues c) f.x f.y f.seed f.row f.outer

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
