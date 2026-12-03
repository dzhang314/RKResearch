module

public import RKCert.ReviewedNative.SDIRK8NinthClockRules00
public import RKCert.ReviewedNative.SDIRK8NinthClockRules01

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.LocalRead
open SmallProjectiveCubicCut IntegerPolyRootReplay PackedCuts ShiftedWords GradedPathHeight

theorem chamber0 {K : Type*} [Field K] [CharZero K] (g : K) (clock : ℕ→K) (root : eval RKCert.Portable.SDIRK8DepthSevenRealDiagonals.d9 g=0)
    (he1p3 : genuine g clock e1p3)
    (he1p34 : genuine g clock e1p34)
    (he1p35 : genuine g clock e1p35)
    (he1p45 : genuine g clock e1p45)
    (he12p4 : genuine g clock e12p4)
    (he13p5 : genuine g clock e13p5)
    (he2p4 : genuine g clock e2p4)
    (he3p5 : genuine g clock e3p5)
    : False := by
  have step := r11.sound checkedr11 g (clock 1) (clock 3) (0:K) root True.intro True.intro (show vZero.fits g 0 from by simp [vZero,ClockValue.fits,eval]) he1p3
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
        have step := r2.sound checkedr2 g (clock 1) (clock 3) (clock 4) root given1 True.intro given4 he1p34
        rcases step with found|found|found
        · exact found
        · have given3 : v2.fits g (clock 3) := found
          have step := r1.sound checkedr1 g (clock 1) (clock 3) (clock 5) root given1 given3 True.intro he1p35
          rcases step with found|found|found
          · exact found
          · exact found
          · have given5 : v5.fits g (clock 5) := found
            have step := r0.sound checkedr0 g (clock 1) (clock 4) (clock 5) root given1 given4 given5 he1p45
            rcases step with found|found|found
            · exact found
            · exact found
            · exact found
        · exact found
    · have given4 : v3.fits g (clock 4) := found
      have step := r6.sound checkedr6 g (clock 1) (clock 3) (clock 4) root given1 True.intro given4 he1p34
      rcases step with found|found|found
      · exact found
      · have given3 : v6.fits g (clock 3) := found
        have step := r5.sound checkedr5 g (clock 1) (clock 3) (clock 5) root given1 given3 True.intro he1p35
        rcases step with found|found|found
        · exact found
        · exact found
        · have given5 : v7.fits g (clock 5) := found
          have step := r4.sound checkedr4 g (clock 1) (clock 4) (clock 5) root given1 given4 given5 he1p45
          rcases step with found|found|found
          · exact found
          · exact found
          · exact found
      · exact found
    · exact found
  · have given3 : v1.fits g (clock 3) := found
    have step := r10.sound checkedr10 g (clock 3) (clock 5) (0:K) root given3 True.intro (show vZero.fits g 0 from by simp [vZero,ClockValue.fits,eval]) he3p5
    rcases step with found|found|found
    · exact found
    · have given5 : v7.fits g (clock 5) := found
      have step := r9.sound checkedr9 g (clock 1) (clock 3) (clock 5) root True.intro given3 given5 he1p35
      rcases step with found|found|found
      · have given1 : v8.fits g (clock 1) := found
        have step := r8.sound checkedr8 g (clock 1) (clock 3) (clock 5) root given1 given3 given5 he13p5
        rcases step with found|found|found
        · exact found
        · exact found
        · exact found
      · exact found
      · exact found
    · exact found
  · exact found

end RKResearch.Certified.Graded.IntegralWord.LocalRead
