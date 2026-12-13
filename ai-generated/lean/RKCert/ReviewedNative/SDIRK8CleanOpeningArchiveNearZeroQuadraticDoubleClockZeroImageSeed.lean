module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockZeroImageRead

@[expose] public section

/-! The first scalar continuation seed is just the literal
bands 17 and 18. The three source atoms are shared across
all four signs. No input atom is normalized in this file. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open RegularClock
open IntegerPolyRootReplay (ZP)

variable {R : Type*} [CommRing R]

def quadraticDoubleZeroImageSeed (a b g : R) : R :=
  quadraticDoubleScaledTensor g (quadraticDoubleZeroImageX a b g) (quadraticDoubleZeroImageY a b g)
    1 [SymmetricSource.q17,SymmetricSource.q18]

theorem quadratic_double_zero_image_tail_step (a b g : R) :
    quadraticDoubleZeroImageTail a b g=
      quadraticDoubleScaledRow g (quadraticDoubleZeroImageX a b g) 2 SymmetricSource.q16+
        quadraticDoubleZeroImageY a b g*quadraticDoubleZeroImageSeed a b g := rfl

private theorem double_image_seed_three (g x y : R) (p q r : ZP) :
    quadraticDoubleScaledTensor g x y 1 [[p,q],[r]]=
      2*IntegerPolyRootReplay.eval (p.take 6) g+x*IntegerPolyRootReplay.eval (q.take 6) g+
        y*IntegerPolyRootReplay.eval (r.take 6) g := by
  simp only [quadraticDoubleScaledTensor,quadraticDoubleScaledRow,Nat.reduceSub,pow_zero,pow_one,one_mul,
    mul_zero,add_zero]

theorem quadratic_double_zero_image_seed_of_atoms (a b g p q r : R)
    (hp : IntegerPolyRootReplay.eval (quadraticDoubleHigh17First.take 6) g=p)
    (hq : IntegerPolyRootReplay.eval (quadraticDoubleHigh17Second.take 6) g=q)
    (hr : IntegerPolyRootReplay.eval (quadraticDoubleHigh18.take 6) g=r) :
    quadraticDoubleZeroImageSeed a b g=
      2*p+quadraticDoubleZeroImageX a b g*q+quadraticDoubleZeroImageY a b g*r := by
  let x := quadraticDoubleZeroImageX a b g
  let y := quadraticDoubleZeroImageY a b g
  have h : [SymmetricSource.q17,SymmetricSource.q18]=
      [[quadraticDoubleHigh17First,quadraticDoubleHigh17Second],[quadraticDoubleHigh18]] := rfl
  have e : quadraticDoubleScaledTensor g x y
      1 [[quadraticDoubleHigh17First,quadraticDoubleHigh17Second],[quadraticDoubleHigh18]]=
        2*IntegerPolyRootReplay.eval (quadraticDoubleHigh17First.take 6) g+
          x*IntegerPolyRootReplay.eval (quadraticDoubleHigh17Second.take 6) g+
          y*IntegerPolyRootReplay.eval (quadraticDoubleHigh18.take 6) g :=
    double_image_seed_three g x y _ _ _
  change quadraticDoubleScaledTensor g x y 1 [SymmetricSource.q17,SymmetricSource.q18]=2*p+x*q+y*r
  calc
    _=quadraticDoubleScaledTensor g x y
      1 [[quadraticDoubleHigh17First,quadraticDoubleHigh17Second],[quadraticDoubleHigh18]] :=
        congrArg (quadraticDoubleScaledTensor g x y 1) h
    _=_ := e
    _=_ := by rw [hp,hq,hr]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
