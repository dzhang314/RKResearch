module

public import RKCert.ReviewedNative.SDIRK8NinthClockRules01
public import RKCert.ReviewedNative.SDIRK8NinthClockRules02
public import RKCert.ReviewedNative.SDIRK8NinthClockRules03

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.LocalRead
open SmallProjectiveCubicCut IntegerPolyRootReplay PackedCuts ShiftedWords GradedPathHeight

theorem chamber3 {K : Type*} [Field K] [CharZero K] (g : K) (clock : ℕ→K) (root : eval RKCert.Portable.SDIRK8DepthSevenRealDiagonals.d9 g=0)
    (he1p3 : genuine g clock e1p3)
    (he1p35 : genuine g clock e1p35)
    (he1p36 : genuine g clock e1p36)
    (he1p56 : genuine g clock e1p56)
    (he12p5 : genuine g clock e12p5)
    (he13p6 : genuine g clock e13p6)
    (he2p5 : genuine g clock e2p5)
    (he3p6 : genuine g clock e3p6)
    : False := by
  have step := r11.sound checkedr11 g (clock 1) (clock 3) (0:K) root True.intro True.intro (show vZero.fits g 0 from by simp [vZero,ClockValue.fits,eval]) he1p3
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
        have step := r20.sound checkedr20 g (clock 1) (clock 3) (clock 5) root given1 True.intro given5 he1p35
        rcases step with found|found|found
        · exact found
        · have given3 : v2.fits g (clock 3) := found
          have step := r13.sound checkedr13 g (clock 1) (clock 3) (clock 6) root given1 given3 True.intro he1p36
          rcases step with found|found|found
          · exact found
          · exact found
          · have given6 : v9.fits g (clock 6) := found
            have step := r19.sound checkedr19 g (clock 1) (clock 5) (clock 6) root given1 given5 given6 he1p56
            rcases step with found|found|found
            · exact found
            · exact found
            · exact found
        · exact found
    · have given5 : v7.fits g (clock 5) := found
      have step := r23.sound checkedr23 g (clock 1) (clock 3) (clock 5) root given1 True.intro given5 he1p35
      rcases step with found|found|found
      · exact found
      · have given3 : v6.fits g (clock 3) := found
        have step := r15.sound checkedr15 g (clock 1) (clock 3) (clock 6) root given1 given3 True.intro he1p36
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
  · have given3 : v1.fits g (clock 3) := found
    have step := r18.sound checkedr18 g (clock 3) (clock 6) (0:K) root given3 True.intro (show vZero.fits g 0 from by simp [vZero,ClockValue.fits,eval]) he3p6
    rcases step with found|found|found
    · exact found
    · have given6 : v10.fits g (clock 6) := found
      have step := r17.sound checkedr17 g (clock 1) (clock 3) (clock 6) root True.intro given3 given6 he1p36
      rcases step with found|found|found
      · have given1 : v8.fits g (clock 1) := found
        have step := r16.sound checkedr16 g (clock 1) (clock 3) (clock 6) root given1 given3 given6 he13p6
        rcases step with found|found|found
        · exact found
        · exact found
        · exact found
      · exact found
      · exact found
    · exact found
  · exact found

end RKResearch.Certified.Graded.IntegralWord.LocalRead
