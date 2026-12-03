module

public import RKCert.ReviewedNative.SDIRK8NinthClockRules03
public import RKCert.ReviewedNative.SDIRK8NinthClockRules06
public import RKCert.ReviewedNative.SDIRK8NinthClockRules08
public import RKCert.ReviewedNative.SDIRK8NinthClockRules10
public import RKCert.ReviewedNative.SDIRK8NinthClockRules11
public import RKCert.ReviewedNative.SDIRK8NinthClockRules12
public import RKCert.ReviewedNative.SDIRK8NinthClockRules14

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.LocalRead
open SmallProjectiveCubicCut IntegerPolyRootReplay PackedCuts ShiftedWords GradedPathHeight

theorem chamber21 {K : Type*} [Field K] [CharZero K] (g : K) (clock : ℕ→K) (root : eval RKCert.Portable.SDIRK8DepthSevenRealDiagonals.d9 g=0)
    (he2p5 : genuine g clock e2p5)
    (he2p56 : genuine g clock e2p56)
    (he2p6 : genuine g clock e2p6)
    (he23p5 : genuine g clock e23p5)
    (he23p6 : genuine g clock e23p6)
    (he3p5 : genuine g clock e3p5)
    (he3p56 : genuine g clock e3p56)
    (he3p6 : genuine g clock e3p6)
    : False := by
  have step := r24.sound checkedr24 g (clock 2) (clock 5) (0:K) root True.intro True.intro (show vZero.fits g 0 from by simp [vZero,ClockValue.fits,eval]) he2p5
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
        have step := r116.sound checkedr116 g (clock 2) (clock 5) (clock 6) root given2 given5 True.intro he2p56
        rcases step with found|found|found
        · exact found
        · exact found
        · have given6 : v29.fits g (clock 6) := found
          have step := r115.sound checkedr115 g (clock 2) (clock 3) (clock 6) root given2 given3 given6 he23p6
          rcases step with found|found|found
          · exact found
          · exact found
          · exact found
    · have given5 : v7.fits g (clock 5) := found
      have step := r118.sound checkedr118 g (clock 2) (clock 5) (clock 6) root given2 given5 True.intro he2p56
      rcases step with found|found|found
      · exact found
      · exact found
      · have given6 : v26.fits g (clock 6) := found
        have step := r95.sound checkedr95 g (clock 3) (clock 6) (0:K) root True.intro given6 (show vZero.fits g 0 from by simp [vZero,ClockValue.fits,eval]) he3p6
        rcases step with found|found|found
        · have given3 : v19.fits g (clock 3) := found
          have step := r117.sound checkedr117 g (clock 2) (clock 3) (clock 5) root given2 given3 given5 he23p5
          rcases step with found|found|found
          · exact found
          · exact found
          · exact found
        · exact found
        · exact found
    · exact found
  · have given5 : v7.fits g (clock 5) := found
    have step := r53.sound checkedr53 g (clock 2) (clock 6) (0:K) root True.intro True.intro (show vZero.fits g 0 from by simp [vZero,ClockValue.fits,eval]) he2p6
    rcases step with found|found|found
    · have given2 : v2.fits g (clock 2) := found
      have step := r118.sound checkedr118 g (clock 2) (clock 5) (clock 6) root given2 given5 True.intro he2p56
      rcases step with found|found|found
      · exact found
      · exact found
      · have given6 : v26.fits g (clock 6) := found
        have step := r95.sound checkedr95 g (clock 3) (clock 6) (0:K) root True.intro given6 (show vZero.fits g 0 from by simp [vZero,ClockValue.fits,eval]) he3p6
        rcases step with found|found|found
        · have given3 : v19.fits g (clock 3) := found
          have step := r117.sound checkedr117 g (clock 2) (clock 3) (clock 5) root given2 given3 given5 he23p5
          rcases step with found|found|found
          · exact found
          · exact found
          · exact found
        · exact found
        · exact found
    · have given6 : v10.fits g (clock 6) := found
      have step := r86.sound checkedr86 g (clock 2) (clock 5) (clock 6) root True.intro given5 given6 he2p56
      rcases step with found|found|found
      · have given2 : v28.fits g (clock 2) := found
        have step := r97.sound checkedr97 g (clock 3) (clock 5) (clock 6) root True.intro given5 given6 he3p56
        rcases step with found|found|found
        · have given3 : v30.fits g (clock 3) := found
          have step := r119.sound checkedr119 g (clock 2) (clock 3) (clock 5) root given2 given3 given5 he23p5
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
