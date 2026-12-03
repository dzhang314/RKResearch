module

public import RKCert.ReviewedNative.SDIRK8NinthClockRules03
public import RKCert.ReviewedNative.SDIRK8NinthClockRules05
public import RKCert.ReviewedNative.SDIRK8NinthClockRules06
public import RKCert.ReviewedNative.SDIRK8NinthClockRules07

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.LocalRead
open SmallProjectiveCubicCut IntegerPolyRootReplay PackedCuts ShiftedWords GradedPathHeight

theorem chamber10 {K : Type*} [Field K] [CharZero K] (g : K) (clock : ℕ→K) (root : eval RKCert.Portable.SDIRK8DepthSevenRealDiagonals.d9 g=0)
    (he1p4 : genuine g clock e1p4)
    (he1p46 : genuine g clock e1p46)
    (he12p6 : genuine g clock e12p6)
    (he14p6 : genuine g clock e14p6)
    (he2p6 : genuine g clock e2p6)
    (he4p6 : genuine g clock e4p6)
    : False := by
  have step := r31.sound checkedr31 g (clock 1) (clock 4) (0:K) root True.intro True.intro (show vZero.fits g 0 from by simp [vZero,ClockValue.fits,eval]) he1p4
  rcases step with found|found|found
  · have given1 : v0.fits g (clock 1) := found
    have step := r53.sound checkedr53 g (clock 2) (clock 6) (0:K) root True.intro True.intro (show vZero.fits g 0 from by simp [vZero,ClockValue.fits,eval]) he2p6
    rcases step with found|found|found
    · have given2 : v2.fits g (clock 2) := found
      have step := r50.sound checkedr50 g (clock 1) (clock 2) (clock 6) root given1 given2 True.intro he12p6
      rcases step with found|found|found
      · exact found
      · exact found
      · have given6 : v9.fits g (clock 6) := found
        have step := r61.sound checkedr61 g (clock 1) (clock 4) (clock 6) root given1 True.intro given6 he1p46
        rcases step with found|found|found
        · exact found
        · have given4 : v14.fits g (clock 4) := found
          have step := r60.sound checkedr60 g (clock 4) (clock 6) (0:K) root given4 given6 (show vZero.fits g 0 from by simp [vZero,ClockValue.fits,eval]) he4p6
          rcases step with found|found|found
          · exact found
          · exact found
          · exact found
        · exact found
    · have given6 : v10.fits g (clock 6) := found
      have step := r63.sound checkedr63 g (clock 1) (clock 4) (clock 6) root given1 True.intro given6 he1p46
      rcases step with found|found|found
      · exact found
      · have given4 : v15.fits g (clock 4) := found
        have step := r62.sound checkedr62 g (clock 1) (clock 4) (clock 6) root given1 given4 given6 he14p6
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
