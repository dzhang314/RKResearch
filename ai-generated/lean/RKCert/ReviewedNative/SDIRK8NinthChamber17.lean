module

public import RKCert.ReviewedNative.SDIRK8NinthClockRules04
public import RKCert.ReviewedNative.SDIRK8NinthClockRules08
public import RKCert.ReviewedNative.SDIRK8NinthClockRules09
public import RKCert.ReviewedNative.SDIRK8NinthClockRules10
public import RKCert.ReviewedNative.SDIRK8NinthClockRules11
public import RKCert.ReviewedNative.SDIRK8NinthClockRules12

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.LocalRead
open SmallProjectiveCubicCut IntegerPolyRootReplay PackedCuts ShiftedWords GradedPathHeight

theorem chamber17 {K : Type*} [Field K] [CharZero K] (g : K) (clock : ℕ→K) (root : eval RKCert.Portable.SDIRK8DepthSevenRealDiagonals.d9 g=0)
    (he1p5 : genuine g clock e1p5)
    (he1p56 : genuine g clock e1p56)
    (he1p6 : genuine g clock e1p6)
    (he13p5 : genuine g clock e13p5)
    (he13p6 : genuine g clock e13p6)
    (he3p5 : genuine g clock e3p5)
    (he3p56 : genuine g clock e3p56)
    (he3p6 : genuine g clock e3p6)
    : False := by
  have step := r38.sound checkedr38 g (clock 1) (clock 5) (0:K) root True.intro True.intro (show vZero.fits g 0 from by simp [vZero,ClockValue.fits,eval]) he1p5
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
        have step := r93.sound checkedr93 g (clock 1) (clock 5) (clock 6) root given1 given5 True.intro he1p56
        rcases step with found|found|found
        · exact found
        · exact found
        · have given6 : v29.fits g (clock 6) := found
          have step := r92.sound checkedr92 g (clock 1) (clock 3) (clock 6) root given1 given3 given6 he13p6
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
        have step := r95.sound checkedr95 g (clock 3) (clock 6) (0:K) root True.intro given6 (show vZero.fits g 0 from by simp [vZero,ClockValue.fits,eval]) he3p6
        rcases step with found|found|found
        · have given3 : v19.fits g (clock 3) := found
          have step := r94.sound checkedr94 g (clock 1) (clock 3) (clock 5) root given1 given3 given5 he13p5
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
        have step := r95.sound checkedr95 g (clock 3) (clock 6) (0:K) root True.intro given6 (show vZero.fits g 0 from by simp [vZero,ClockValue.fits,eval]) he3p6
        rcases step with found|found|found
        · have given3 : v19.fits g (clock 3) := found
          have step := r94.sound checkedr94 g (clock 1) (clock 3) (clock 5) root given1 given3 given5 he13p5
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
        have step := r97.sound checkedr97 g (clock 3) (clock 5) (clock 6) root True.intro given5 given6 he3p56
        rcases step with found|found|found
        · have given3 : v30.fits g (clock 3) := found
          have step := r96.sound checkedr96 g (clock 1) (clock 3) (clock 5) root given1 given3 given5 he13p5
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
