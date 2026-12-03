module

public import RKCert.ReviewedNative.SDIRK8NinthClockRules00
public import RKCert.ReviewedNative.SDIRK8NinthClockRules05
public import RKCert.ReviewedNative.SDIRK8NinthClockRules09
public import RKCert.ReviewedNative.SDIRK8NinthClockRules11
public import RKCert.ReviewedNative.SDIRK8NinthClockRules13
public import RKCert.ReviewedNative.SDIRK8NinthClockRules14

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.LocalRead
open SmallProjectiveCubicCut IntegerPolyRootReplay PackedCuts ShiftedWords GradedPathHeight

theorem chamber20 {K : Type*} [Field K] [CharZero K] (g : K) (clock : ℕ→K) (root : eval RKCert.Portable.SDIRK8DepthSevenRealDiagonals.d9 g=0)
    (he2p4 : genuine g clock e2p4)
    (he2p46 : genuine g clock e2p46)
    (he23p6 : genuine g clock e23p6)
    (he24p6 : genuine g clock e24p6)
    (he3p6 : genuine g clock e3p6)
    (he4p6 : genuine g clock e4p6)
    : False := by
  have step := r7.sound checkedr7 g (clock 2) (clock 4) (0:K) root True.intro True.intro (show vZero.fits g 0 from by simp [vZero,ClockValue.fits,eval]) he2p4
  rcases step with found|found|found
  · have given2 : v2.fits g (clock 2) := found
    have step := r91.sound checkedr91 g (clock 3) (clock 6) (0:K) root True.intro True.intro (show vZero.fits g 0 from by simp [vZero,ClockValue.fits,eval]) he3p6
    rcases step with found|found|found
    · have given3 : v19.fits g (clock 3) := found
      have step := r112.sound checkedr112 g (clock 2) (clock 3) (clock 6) root given2 given3 True.intro he23p6
      rcases step with found|found|found
      · exact found
      · exact found
      · have given6 : v21.fits g (clock 6) := found
        have step := r111.sound checkedr111 g (clock 2) (clock 4) (clock 6) root given2 True.intro given6 he2p46
        rcases step with found|found|found
        · exact found
        · have given4 : v19.fits g (clock 4) := found
          have step := r88.sound checkedr88 g (clock 4) (clock 6) (0:K) root given4 given6 (show vZero.fits g 0 from by simp [vZero,ClockValue.fits,eval]) he4p6
          rcases step with found|found|found
          · exact found
          · exact found
          · exact found
        · exact found
    · have given6 : v10.fits g (clock 6) := found
      have step := r114.sound checkedr114 g (clock 2) (clock 4) (clock 6) root given2 True.intro given6 he2p46
      rcases step with found|found|found
      · exact found
      · have given4 : v15.fits g (clock 4) := found
        have step := r113.sound checkedr113 g (clock 2) (clock 4) (clock 6) root given2 given4 given6 he24p6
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
      have step := r78.sound checkedr78 g (clock 2) (clock 4) (clock 6) root True.intro given4 given6 he2p46
      rcases step with found|found|found
      · have given2 : v23.fits g (clock 2) := found
        have step := r105.sound checkedr105 g (clock 2) (clock 4) (clock 6) root given2 given4 given6 he24p6
        rcases step with found|found|found
        · exact found
        · exact found
        · exact found
      · exact found
      · exact found
    · exact found
  · exact found

end RKResearch.Certified.Graded.IntegralWord.LocalRead
