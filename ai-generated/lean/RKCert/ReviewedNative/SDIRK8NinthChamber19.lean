module

public import RKCert.ReviewedNative.SDIRK8NinthClockRules00
public import RKCert.ReviewedNative.SDIRK8NinthClockRules03
public import RKCert.ReviewedNative.SDIRK8NinthClockRules08
public import RKCert.ReviewedNative.SDIRK8NinthClockRules09
public import RKCert.ReviewedNative.SDIRK8NinthClockRules12
public import RKCert.ReviewedNative.SDIRK8NinthClockRules13

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.LocalRead
open SmallProjectiveCubicCut IntegerPolyRootReplay PackedCuts ShiftedWords GradedPathHeight

theorem chamber19 {K : Type*} [Field K] [CharZero K] (g : K) (clock : ℕ→K) (root : eval RKCert.Portable.SDIRK8DepthSevenRealDiagonals.d9 g=0)
    (he2p4 : genuine g clock e2p4)
    (he2p45 : genuine g clock e2p45)
    (he2p46 : genuine g clock e2p46)
    (he2p5 : genuine g clock e2p5)
    (he2p56 : genuine g clock e2p56)
    (he2p6 : genuine g clock e2p6)
    (he23p5 : genuine g clock e23p5)
    (he3p5 : genuine g clock e3p5)
    : False := by
  have step := r7.sound checkedr7 g (clock 2) (clock 4) (0:K) root True.intro True.intro (show vZero.fits g 0 from by simp [vZero,ClockValue.fits,eval]) he2p4
  rcases step with found|found|found
  · have given2 : v2.fits g (clock 2) := found
    have step := r68.sound checkedr68 g (clock 3) (clock 5) (0:K) root True.intro True.intro (show vZero.fits g 0 from by simp [vZero,ClockValue.fits,eval]) he3p5
    rcases step with found|found|found
    · have given3 : v19.fits g (clock 3) := found
      have step := r101.sound checkedr101 g (clock 2) (clock 3) (clock 5) root given2 given3 True.intro he23p5
      rcases step with found|found|found
      · exact found
      · exact found
      · have given5 : v20.fits g (clock 5) := found
        have step := r100.sound checkedr100 g (clock 2) (clock 4) (clock 5) root given2 True.intro given5 he2p45
        rcases step with found|found|found
        · exact found
        · have given4 : v19.fits g (clock 4) := found
          have step := r99.sound checkedr99 g (clock 2) (clock 4) (clock 6) root given2 given4 True.intro he2p46
          rcases step with found|found|found
          · exact found
          · exact found
          · have given6 : v21.fits g (clock 6) := found
            have step := r98.sound checkedr98 g (clock 2) (clock 5) (clock 6) root given2 given5 given6 he2p56
            rcases step with found|found|found
            · exact found
            · exact found
            · exact found
        · exact found
    · have given5 : v7.fits g (clock 5) := found
      have step := r104.sound checkedr104 g (clock 2) (clock 4) (clock 5) root given2 True.intro given5 he2p45
      rcases step with found|found|found
      · exact found
      · have given4 : v15.fits g (clock 4) := found
        have step := r103.sound checkedr103 g (clock 2) (clock 4) (clock 6) root given2 given4 True.intro he2p46
        rcases step with found|found|found
        · exact found
        · exact found
        · have given6 : v10.fits g (clock 6) := found
          have step := r102.sound checkedr102 g (clock 2) (clock 5) (clock 6) root given2 given5 given6 he2p56
          rcases step with found|found|found
          · exact found
          · exact found
          · exact found
      · exact found
    · exact found
  · have given4 : v3.fits g (clock 4) := found
    have step := r24.sound checkedr24 g (clock 2) (clock 5) (0:K) root True.intro True.intro (show vZero.fits g 0 from by simp [vZero,ClockValue.fits,eval]) he2p5
    rcases step with found|found|found
    · have given2 : v2.fits g (clock 2) := found
      have step := r108.sound checkedr108 g (clock 2) (clock 4) (clock 5) root given2 given4 True.intro he2p45
      rcases step with found|found|found
      · exact found
      · exact found
      · have given5 : v17.fits g (clock 5) := found
        have step := r107.sound checkedr107 g (clock 2) (clock 4) (clock 6) root given2 given4 True.intro he2p46
        rcases step with found|found|found
        · exact found
        · exact found
        · have given6 : v18.fits g (clock 6) := found
          have step := r106.sound checkedr106 g (clock 2) (clock 5) (clock 6) root given2 given5 given6 he2p56
          rcases step with found|found|found
          · exact found
          · exact found
          · exact found
    · have given5 : v7.fits g (clock 5) := found
      have step := r74.sound checkedr74 g (clock 2) (clock 4) (clock 5) root True.intro given4 given5 he2p45
      rcases step with found|found|found
      · have given2 : v23.fits g (clock 2) := found
        have step := r110.sound checkedr110 g (clock 2) (clock 6) (0:K) root given2 True.intro (show vZero.fits g 0 from by simp [vZero,ClockValue.fits,eval]) he2p6
        rcases step with found|found|found
        · exact found
        · have given6 : v10.fits g (clock 6) := found
          have step := r109.sound checkedr109 g (clock 2) (clock 5) (clock 6) root given2 given5 given6 he2p56
          rcases step with found|found|found
          · exact found
          · exact found
          · exact found
        · exact found
      · exact found
      · exact found
    · exact found
  · exact found

end RKResearch.Certified.Graded.IntegralWord.LocalRead
