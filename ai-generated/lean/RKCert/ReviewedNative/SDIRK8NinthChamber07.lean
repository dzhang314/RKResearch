module

public import RKCert.ReviewedNative.SDIRK8NinthClockRules02
public import RKCert.ReviewedNative.SDIRK8NinthClockRules03
public import RKCert.ReviewedNative.SDIRK8NinthClockRules04
public import RKCert.ReviewedNative.SDIRK8NinthClockRules05

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.LocalRead
open SmallProjectiveCubicCut IntegerPolyRootReplay PackedCuts ShiftedWords GradedPathHeight

theorem chamber7 {K : Type*} [Field K] [CharZero K] (g : K) (clock : ℕ→K) (root : eval RKCert.Portable.SDIRK8DepthSevenRealDiagonals.d9 g=0)
    (he1p4 : genuine g clock e1p4)
    (he1p45 : genuine g clock e1p45)
    (he1p46 : genuine g clock e1p46)
    (he1p56 : genuine g clock e1p56)
    (he12p5 : genuine g clock e12p5)
    (he14p6 : genuine g clock e14p6)
    (he2p5 : genuine g clock e2p5)
    (he4p6 : genuine g clock e4p6)
    : False := by
  have step := r31.sound checkedr31 g (clock 1) (clock 4) (0:K) root True.intro True.intro (show vZero.fits g 0 from by simp [vZero,ClockValue.fits,eval]) he1p4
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
        have step := r40.sound checkedr40 g (clock 1) (clock 4) (clock 5) root given1 True.intro given5 he1p45
        rcases step with found|found|found
        · exact found
        · have given4 : v14.fits g (clock 4) := found
          have step := r39.sound checkedr39 g (clock 1) (clock 4) (clock 6) root given1 given4 True.intro he1p46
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
    have step := r45.sound checkedr45 g (clock 4) (clock 6) (0:K) root given4 True.intro (show vZero.fits g 0 from by simp [vZero,ClockValue.fits,eval]) he4p6
    rcases step with found|found|found
    · exact found
    · have given6 : v10.fits g (clock 6) := found
      have step := r44.sound checkedr44 g (clock 1) (clock 4) (clock 6) root True.intro given4 given6 he1p46
      rcases step with found|found|found
      · have given1 : v16.fits g (clock 1) := found
        have step := r43.sound checkedr43 g (clock 1) (clock 4) (clock 6) root given1 given4 given6 he14p6
        rcases step with found|found|found
        · exact found
        · exact found
        · exact found
      · exact found
      · exact found
    · exact found
  · exact found

end RKResearch.Certified.Graded.IntegralWord.LocalRead
