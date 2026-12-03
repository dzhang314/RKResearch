module

public import RKCert.ReviewedNative.SDIRK8NinthClockRules00
public import RKCert.ReviewedNative.SDIRK8NinthClockRules03
public import RKCert.ReviewedNative.SDIRK8NinthClockRules04
public import RKCert.ReviewedNative.SDIRK8NinthClockRules07
public import RKCert.ReviewedNative.SDIRK8NinthClockRules08
public import RKCert.ReviewedNative.SDIRK8NinthClockRules09

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.LocalRead
open SmallProjectiveCubicCut IntegerPolyRootReplay PackedCuts ShiftedWords GradedPathHeight

theorem chamber11 {K : Type*} [Field K] [CharZero K] (g : K) (clock : ℕ→K) (root : eval RKCert.Portable.SDIRK8DepthSevenRealDiagonals.d9 g=0)
    (he1p4 : genuine g clock e1p4)
    (he1p45 : genuine g clock e1p45)
    (he1p5 : genuine g clock e1p5)
    (he12p4 : genuine g clock e12p4)
    (he12p5 : genuine g clock e12p5)
    (he2p4 : genuine g clock e2p4)
    (he2p45 : genuine g clock e2p45)
    (he2p5 : genuine g clock e2p5)
    : False := by
  have step := r31.sound checkedr31 g (clock 1) (clock 4) (0:K) root True.intro True.intro (show vZero.fits g 0 from by simp [vZero,ClockValue.fits,eval]) he1p4
  rcases step with found|found|found
  · have given1 : v0.fits g (clock 1) := found
    have step := r7.sound checkedr7 g (clock 2) (clock 4) (0:K) root True.intro True.intro (show vZero.fits g 0 from by simp [vZero,ClockValue.fits,eval]) he2p4
    rcases step with found|found|found
    · have given2 : v2.fits g (clock 2) := found
      have step := r3.sound checkedr3 g (clock 1) (clock 2) (clock 4) root given1 given2 True.intro he12p4
      rcases step with found|found|found
      · exact found
      · exact found
      · have given4 : v4.fits g (clock 4) := found
        have step := r70.sound checkedr70 g (clock 1) (clock 4) (clock 5) root given1 given4 True.intro he1p45
        rcases step with found|found|found
        · exact found
        · exact found
        · have given5 : v22.fits g (clock 5) := found
          have step := r69.sound checkedr69 g (clock 1) (clock 2) (clock 5) root given1 given2 given5 he12p5
          rcases step with found|found|found
          · exact found
          · exact found
          · exact found
    · have given4 : v3.fits g (clock 4) := found
      have step := r56.sound checkedr56 g (clock 1) (clock 4) (clock 5) root given1 given4 True.intro he1p45
      rcases step with found|found|found
      · exact found
      · exact found
      · have given5 : v17.fits g (clock 5) := found
        have step := r72.sound checkedr72 g (clock 2) (clock 5) (0:K) root True.intro given5 (show vZero.fits g 0 from by simp [vZero,ClockValue.fits,eval]) he2p5
        rcases step with found|found|found
        · have given2 : v2.fits g (clock 2) := found
          have step := r71.sound checkedr71 g (clock 1) (clock 2) (clock 4) root given1 given2 given4 he12p4
          rcases step with found|found|found
          · exact found
          · exact found
          · exact found
        · exact found
        · exact found
    · exact found
  · have given4 : v3.fits g (clock 4) := found
    have step := r38.sound checkedr38 g (clock 1) (clock 5) (0:K) root True.intro True.intro (show vZero.fits g 0 from by simp [vZero,ClockValue.fits,eval]) he1p5
    rcases step with found|found|found
    · have given1 : v0.fits g (clock 1) := found
      have step := r56.sound checkedr56 g (clock 1) (clock 4) (clock 5) root given1 given4 True.intro he1p45
      rcases step with found|found|found
      · exact found
      · exact found
      · have given5 : v17.fits g (clock 5) := found
        have step := r72.sound checkedr72 g (clock 2) (clock 5) (0:K) root True.intro given5 (show vZero.fits g 0 from by simp [vZero,ClockValue.fits,eval]) he2p5
        rcases step with found|found|found
        · have given2 : v2.fits g (clock 2) := found
          have step := r71.sound checkedr71 g (clock 1) (clock 2) (clock 4) root given1 given2 given4 he12p4
          rcases step with found|found|found
          · exact found
          · exact found
          · exact found
        · exact found
        · exact found
    · have given5 : v7.fits g (clock 5) := found
      have step := r59.sound checkedr59 g (clock 1) (clock 4) (clock 5) root True.intro given4 given5 he1p45
      rcases step with found|found|found
      · have given1 : v16.fits g (clock 1) := found
        have step := r74.sound checkedr74 g (clock 2) (clock 4) (clock 5) root True.intro given4 given5 he2p45
        rcases step with found|found|found
        · have given2 : v23.fits g (clock 2) := found
          have step := r73.sound checkedr73 g (clock 1) (clock 2) (clock 4) root given1 given2 given4 he12p4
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
