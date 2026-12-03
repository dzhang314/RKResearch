module

public import RKCert.ReviewedNative.SDIRK8NinthClockRules00
public import RKCert.ReviewedNative.SDIRK8NinthClockRules01
public import RKCert.ReviewedNative.SDIRK8NinthClockRules03
public import RKCert.ReviewedNative.SDIRK8NinthClockRules04

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.LocalRead
open SmallProjectiveCubicCut IntegerPolyRootReplay PackedCuts ShiftedWords GradedPathHeight

theorem chamber4 {K : Type*} [Field K] [CharZero K] (g : K) (clock : ℕ→K) (root : eval RKCert.Portable.SDIRK8DepthSevenRealDiagonals.d9 g=0)
    (he1p3 : genuine g clock e1p3)
    (he1p34 : genuine g clock e1p34)
    (he1p36 : genuine g clock e1p36)
    (he1p4 : genuine g clock e1p4)
    (he1p46 : genuine g clock e1p46)
    (he1p6 : genuine g clock e1p6)
    (he12p4 : genuine g clock e12p4)
    (he2p4 : genuine g clock e2p4)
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
          have step := r13.sound checkedr13 g (clock 1) (clock 3) (clock 6) root given1 given3 True.intro he1p36
          rcases step with found|found|found
          · exact found
          · exact found
          · have given6 : v9.fits g (clock 6) := found
            have step := r12.sound checkedr12 g (clock 1) (clock 4) (clock 6) root given1 given4 given6 he1p46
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
        have step := r15.sound checkedr15 g (clock 1) (clock 3) (clock 6) root given1 given3 True.intro he1p36
        rcases step with found|found|found
        · exact found
        · exact found
        · have given6 : v10.fits g (clock 6) := found
          have step := r14.sound checkedr14 g (clock 1) (clock 4) (clock 6) root given1 given4 given6 he1p46
          rcases step with found|found|found
          · exact found
          · exact found
          · exact found
      · exact found
    · exact found
  · have given3 : v1.fits g (clock 3) := found
    have step := r31.sound checkedr31 g (clock 1) (clock 4) (0:K) root True.intro True.intro (show vZero.fits g 0 from by simp [vZero,ClockValue.fits,eval]) he1p4
    rcases step with found|found|found
    · have given1 : v0.fits g (clock 1) := found
      have step := r27.sound checkedr27 g (clock 1) (clock 3) (clock 4) root given1 given3 True.intro he1p34
      rcases step with found|found|found
      · exact found
      · exact found
      · have given4 : v11.fits g (clock 4) := found
        have step := r33.sound checkedr33 g (clock 1) (clock 3) (clock 6) root given1 given3 True.intro he1p36
        rcases step with found|found|found
        · exact found
        · exact found
        · have given6 : v13.fits g (clock 6) := found
          have step := r32.sound checkedr32 g (clock 1) (clock 4) (clock 6) root given1 given4 given6 he1p46
          rcases step with found|found|found
          · exact found
          · exact found
          · exact found
    · have given4 : v3.fits g (clock 4) := found
      have step := r30.sound checkedr30 g (clock 1) (clock 3) (clock 4) root True.intro given3 given4 he1p34
      rcases step with found|found|found
      · have given1 : v8.fits g (clock 1) := found
        have step := r35.sound checkedr35 g (clock 1) (clock 6) (0:K) root given1 True.intro (show vZero.fits g 0 from by simp [vZero,ClockValue.fits,eval]) he1p6
        rcases step with found|found|found
        · exact found
        · have given6 : v10.fits g (clock 6) := found
          have step := r34.sound checkedr34 g (clock 1) (clock 4) (clock 6) root given1 given4 given6 he1p46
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
