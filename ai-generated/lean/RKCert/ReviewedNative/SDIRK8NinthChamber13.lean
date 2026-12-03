module

public import RKCert.ReviewedNative.SDIRK8NinthClockRules00
public import RKCert.ReviewedNative.SDIRK8NinthClockRules03
public import RKCert.ReviewedNative.SDIRK8NinthClockRules05
public import RKCert.ReviewedNative.SDIRK8NinthClockRules06
public import RKCert.ReviewedNative.SDIRK8NinthClockRules08
public import RKCert.ReviewedNative.SDIRK8NinthClockRules09

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.LocalRead
open SmallProjectiveCubicCut IntegerPolyRootReplay PackedCuts ShiftedWords GradedPathHeight

theorem chamber13 {K : Type*} [Field K] [CharZero K] (g : K) (clock : ℕ→K) (root : eval RKCert.Portable.SDIRK8DepthSevenRealDiagonals.d9 g=0)
    (he1p4 : genuine g clock e1p4)
    (he1p46 : genuine g clock e1p46)
    (he1p6 : genuine g clock e1p6)
    (he12p4 : genuine g clock e12p4)
    (he12p6 : genuine g clock e12p6)
    (he2p4 : genuine g clock e2p4)
    (he2p46 : genuine g clock e2p46)
    (he2p6 : genuine g clock e2p6)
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
        have step := r76.sound checkedr76 g (clock 1) (clock 4) (clock 6) root given1 given4 True.intro he1p46
        rcases step with found|found|found
        · exact found
        · exact found
        · have given6 : v24.fits g (clock 6) := found
          have step := r75.sound checkedr75 g (clock 1) (clock 2) (clock 6) root given1 given2 given6 he12p6
          rcases step with found|found|found
          · exact found
          · exact found
          · exact found
    · have given4 : v3.fits g (clock 4) := found
      have step := r55.sound checkedr55 g (clock 1) (clock 4) (clock 6) root given1 given4 True.intro he1p46
      rcases step with found|found|found
      · exact found
      · exact found
      · have given6 : v18.fits g (clock 6) := found
        have step := r77.sound checkedr77 g (clock 2) (clock 6) (0:K) root True.intro given6 (show vZero.fits g 0 from by simp [vZero,ClockValue.fits,eval]) he2p6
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
    have step := r79.sound checkedr79 g (clock 1) (clock 6) (0:K) root True.intro True.intro (show vZero.fits g 0 from by simp [vZero,ClockValue.fits,eval]) he1p6
    rcases step with found|found|found
    · have given1 : v0.fits g (clock 1) := found
      have step := r55.sound checkedr55 g (clock 1) (clock 4) (clock 6) root given1 given4 True.intro he1p46
      rcases step with found|found|found
      · exact found
      · exact found
      · have given6 : v18.fits g (clock 6) := found
        have step := r77.sound checkedr77 g (clock 2) (clock 6) (0:K) root True.intro given6 (show vZero.fits g 0 from by simp [vZero,ClockValue.fits,eval]) he2p6
        rcases step with found|found|found
        · have given2 : v2.fits g (clock 2) := found
          have step := r71.sound checkedr71 g (clock 1) (clock 2) (clock 4) root given1 given2 given4 he12p4
          rcases step with found|found|found
          · exact found
          · exact found
          · exact found
        · exact found
        · exact found
    · have given6 : v10.fits g (clock 6) := found
      have step := r44.sound checkedr44 g (clock 1) (clock 4) (clock 6) root True.intro given4 given6 he1p46
      rcases step with found|found|found
      · have given1 : v16.fits g (clock 1) := found
        have step := r78.sound checkedr78 g (clock 2) (clock 4) (clock 6) root True.intro given4 given6 he2p46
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
