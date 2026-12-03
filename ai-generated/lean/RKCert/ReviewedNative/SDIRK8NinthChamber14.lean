module

public import RKCert.ReviewedNative.SDIRK8NinthClockRules02
public import RKCert.ReviewedNative.SDIRK8NinthClockRules03
public import RKCert.ReviewedNative.SDIRK8NinthClockRules04
public import RKCert.ReviewedNative.SDIRK8NinthClockRules05
public import RKCert.ReviewedNative.SDIRK8NinthClockRules06
public import RKCert.ReviewedNative.SDIRK8NinthClockRules07
public import RKCert.ReviewedNative.SDIRK8NinthClockRules08

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.LocalRead
open SmallProjectiveCubicCut IntegerPolyRootReplay PackedCuts ShiftedWords GradedPathHeight

theorem chamber14 {K : Type*} [Field K] [CharZero K] (g : K) (clock : ℕ→K) (root : eval RKCert.Portable.SDIRK8DepthSevenRealDiagonals.d9 g=0)
    (he1p4 : genuine g clock e1p4)
    (he1p45 : genuine g clock e1p45)
    (he1p46 : genuine g clock e1p46)
    (he1p5 : genuine g clock e1p5)
    (he1p56 : genuine g clock e1p56)
    (he1p6 : genuine g clock e1p6)
    (he13p5 : genuine g clock e13p5)
    (he3p5 : genuine g clock e3p5)
    : False := by
  have step := r31.sound checkedr31 g (clock 1) (clock 4) (0:K) root True.intro True.intro (show vZero.fits g 0 from by simp [vZero,ClockValue.fits,eval]) he1p4
  rcases step with found|found|found
  · have given1 : v0.fits g (clock 1) := found
    have step := r68.sound checkedr68 g (clock 3) (clock 5) (0:K) root True.intro True.intro (show vZero.fits g 0 from by simp [vZero,ClockValue.fits,eval]) he3p5
    rcases step with found|found|found
    · have given3 : v19.fits g (clock 3) := found
      have step := r67.sound checkedr67 g (clock 1) (clock 3) (clock 5) root given1 given3 True.intro he13p5
      rcases step with found|found|found
      · exact found
      · exact found
      · have given5 : v20.fits g (clock 5) := found
        have step := r66.sound checkedr66 g (clock 1) (clock 4) (clock 5) root given1 True.intro given5 he1p45
        rcases step with found|found|found
        · exact found
        · have given4 : v19.fits g (clock 4) := found
          have step := r65.sound checkedr65 g (clock 1) (clock 4) (clock 6) root given1 given4 True.intro he1p46
          rcases step with found|found|found
          · exact found
          · exact found
          · have given6 : v21.fits g (clock 6) := found
            have step := r64.sound checkedr64 g (clock 1) (clock 5) (clock 6) root given1 given5 given6 he1p56
            rcases step with found|found|found
            · exact found
            · exact found
            · exact found
        · exact found
    · have given5 : v7.fits g (clock 5) := found
      have step := r42.sound checkedr42 g (clock 1) (clock 4) (clock 5) root given1 True.intro given5 he1p45
      rcases step with found|found|found
      · exact found
      · have given4 : v15.fits g (clock 4) := found
        have step := r41.sound checkedr41 g (clock 1) (clock 4) (clock 6) root given1 given4 True.intro he1p46
        rcases step with found|found|found
        · exact found
        · exact found
        · have given6 : v10.fits g (clock 6) := found
          have step := r22.sound checkedr22 g (clock 1) (clock 5) (clock 6) root given1 given5 given6 he1p56
          rcases step with found|found|found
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
        have step := r55.sound checkedr55 g (clock 1) (clock 4) (clock 6) root given1 given4 True.intro he1p46
        rcases step with found|found|found
        · exact found
        · exact found
        · have given6 : v18.fits g (clock 6) := found
          have step := r54.sound checkedr54 g (clock 1) (clock 5) (clock 6) root given1 given5 given6 he1p56
          rcases step with found|found|found
          · exact found
          · exact found
          · exact found
    · have given5 : v7.fits g (clock 5) := found
      have step := r59.sound checkedr59 g (clock 1) (clock 4) (clock 5) root True.intro given4 given5 he1p45
      rcases step with found|found|found
      · have given1 : v16.fits g (clock 1) := found
        have step := r58.sound checkedr58 g (clock 1) (clock 6) (0:K) root given1 True.intro (show vZero.fits g 0 from by simp [vZero,ClockValue.fits,eval]) he1p6
        rcases step with found|found|found
        · exact found
        · have given6 : v10.fits g (clock 6) := found
          have step := r57.sound checkedr57 g (clock 1) (clock 5) (clock 6) root given1 given5 given6 he1p56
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
