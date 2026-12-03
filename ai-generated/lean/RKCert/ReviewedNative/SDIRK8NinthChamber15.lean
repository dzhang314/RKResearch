module

public import RKCert.ReviewedNative.SDIRK8NinthClockRules02
public import RKCert.ReviewedNative.SDIRK8NinthClockRules03
public import RKCert.ReviewedNative.SDIRK8NinthClockRules04
public import RKCert.ReviewedNative.SDIRK8NinthClockRules09
public import RKCert.ReviewedNative.SDIRK8NinthClockRules10

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.LocalRead
open SmallProjectiveCubicCut IntegerPolyRootReplay PackedCuts ShiftedWords GradedPathHeight

theorem chamber15 {K : Type*} [Field K] [CharZero K] (g : K) (clock : ℕ→K) (root : eval RKCert.Portable.SDIRK8DepthSevenRealDiagonals.d9 g=0)
    (he1p5 : genuine g clock e1p5)
    (he1p56 : genuine g clock e1p56)
    (he1p6 : genuine g clock e1p6)
    (he12p5 : genuine g clock e12p5)
    (he12p6 : genuine g clock e12p6)
    (he2p5 : genuine g clock e2p5)
    (he2p56 : genuine g clock e2p56)
    (he2p6 : genuine g clock e2p6)
    : False := by
  have step := r38.sound checkedr38 g (clock 1) (clock 5) (0:K) root True.intro True.intro (show vZero.fits g 0 from by simp [vZero,ClockValue.fits,eval]) he1p5
  rcases step with found|found|found
  · have given1 : v0.fits g (clock 1) := found
    have step := r24.sound checkedr24 g (clock 2) (clock 5) (0:K) root True.intro True.intro (show vZero.fits g 0 from by simp [vZero,ClockValue.fits,eval]) he2p5
    rcases step with found|found|found
    · have given2 : v2.fits g (clock 2) := found
      have step := r21.sound checkedr21 g (clock 1) (clock 2) (clock 5) root given1 given2 True.intro he12p5
      rcases step with found|found|found
      · exact found
      · exact found
      · have given5 : v5.fits g (clock 5) := found
        have step := r81.sound checkedr81 g (clock 1) (clock 5) (clock 6) root given1 given5 True.intro he1p56
        rcases step with found|found|found
        · exact found
        · exact found
        · have given6 : v25.fits g (clock 6) := found
          have step := r80.sound checkedr80 g (clock 1) (clock 2) (clock 6) root given1 given2 given6 he12p6
          rcases step with found|found|found
          · exact found
          · exact found
          · exact found
    · have given5 : v7.fits g (clock 5) := found
      have step := r84.sound checkedr84 g (clock 1) (clock 5) (clock 6) root given1 given5 True.intro he1p56
      rcases step with found|found|found
      · exact found
      · exact found
      · have given6 : v26.fits g (clock 6) := found
        have step := r83.sound checkedr83 g (clock 2) (clock 6) (0:K) root True.intro given6 (show vZero.fits g 0 from by simp [vZero,ClockValue.fits,eval]) he2p6
        rcases step with found|found|found
        · have given2 : v2.fits g (clock 2) := found
          have step := r82.sound checkedr82 g (clock 1) (clock 2) (clock 5) root given1 given2 given5 he12p5
          rcases step with found|found|found
          · exact found
          · exact found
          · exact found
        · exact found
        · exact found
    · exact found
  · have given5 : v7.fits g (clock 5) := found
    have step := r79.sound checkedr79 g (clock 1) (clock 6) (0:K) root True.intro True.intro (show vZero.fits g 0 from by simp [vZero,ClockValue.fits,eval]) he1p6
    rcases step with found|found|found
    · have given1 : v0.fits g (clock 1) := found
      have step := r84.sound checkedr84 g (clock 1) (clock 5) (clock 6) root given1 given5 True.intro he1p56
      rcases step with found|found|found
      · exact found
      · exact found
      · have given6 : v26.fits g (clock 6) := found
        have step := r83.sound checkedr83 g (clock 2) (clock 6) (0:K) root True.intro given6 (show vZero.fits g 0 from by simp [vZero,ClockValue.fits,eval]) he2p6
        rcases step with found|found|found
        · have given2 : v2.fits g (clock 2) := found
          have step := r82.sound checkedr82 g (clock 1) (clock 2) (clock 5) root given1 given2 given5 he12p5
          rcases step with found|found|found
          · exact found
          · exact found
          · exact found
        · exact found
        · exact found
    · have given6 : v10.fits g (clock 6) := found
      have step := r87.sound checkedr87 g (clock 1) (clock 5) (clock 6) root True.intro given5 given6 he1p56
      rcases step with found|found|found
      · have given1 : v27.fits g (clock 1) := found
        have step := r86.sound checkedr86 g (clock 2) (clock 5) (clock 6) root True.intro given5 given6 he2p56
        rcases step with found|found|found
        · have given2 : v28.fits g (clock 2) := found
          have step := r85.sound checkedr85 g (clock 1) (clock 2) (clock 5) root given1 given2 given5 he12p5
          rcases step with found|found|found
          · exact found
          · exact found
          · exact found
        · exact found
        · exact found
      · exact found
      · exact found
    · exact found
  · exact found

end RKResearch.Certified.Graded.IntegralWord.LocalRead
