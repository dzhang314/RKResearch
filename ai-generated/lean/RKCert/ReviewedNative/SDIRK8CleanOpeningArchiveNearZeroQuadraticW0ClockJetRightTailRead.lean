module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0ClockJetRightRead

@[expose] public section

/-! Three remaining limbs of the same clock-jet right factor.
The selector excludes the already paid radical limb one. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open IntegerPolyRootReplay (ZP shift eval_shift)
open IntegerPolyRootReplay.Packing (equalCheck eq_of_packed)

def quadraticW0ClockJetRightTailIndex : Fin 3→Fin 4 := ![0,2,3]

def quadraticW0ClockJetRightTailCheck (s : Fin 3) (base : ℕ) (rem high : ZP) : Bool :=
  equalCheck base (quadraticW0ClockJetRightExpr (quadraticW0ClockJetRightTailIndex s))
    (.plus (.atom rem) (.times (.atom (shift [1] 21)) (.atom high)))

theorem quadratic_w0_clock_jet_right_tail_carry {R : Type*} [CommRing R] (t : R) (s : Fin 3)
    (base : ℕ) (rem high : ZP) (nil : t^21=0)
    (check : quadraticW0ClockJetRightTailCheck s base rem high=true) :
    IntegerPolyRootReplay.Packing.read t (quadraticW0ClockJetRightExpr (quadraticW0ClockJetRightTailIndex s))=
      IntegerPolyRootReplay.eval rem t := by
  have sh : IntegerPolyRootReplay.eval (shift [1] 21) t=t^21 := by
    rw [eval_shift]
    simp [IntegerPolyRootReplay.eval]
  have h : equalCheck base (quadraticW0ClockJetRightExpr (quadraticW0ClockJetRightTailIndex s))
      (.plus (.atom rem) (.times (.atom (shift [1] 21)) (.atom high)))=true := check
  have e:=eq_of_packed t h
  simpa only [IntegerPolyRootReplay.Packing.read,sh,nil,zero_mul,add_zero] using e

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
