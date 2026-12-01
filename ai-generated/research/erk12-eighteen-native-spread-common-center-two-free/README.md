# ERK12 width 18: actual shared-root center leaves at most one free clock

This packet treats the original sharp true late-line chart. Its
clock/weight masks are the original ones, and it does not
assume that the quintic is all raw.
The actual prior residual degree cap leaves at most two free
common roots at the central input. If there are two, their
actual next event must open one, paying the saturated
normalized numerator. The true opened diagonal and the three
other paid model reads violate the fixed two-cardinal
scalar test. Therefore at most one actual common root is
unopened at that center. The independent residual flag gives
the exact forward primitive room after all common roots are
open and the next event is residual.

Compile in this order, one thread with the published
prerequisites already on the Lean path:
1. `ERK12WidthEighteenSpreadCommonTwoFreePaidExclusion` imports
   SpreadCommonMixedMaskPaid, ERKNativeFiniteClockSaturatedNumerator,
   ERK12NativeTwoFreePayoutOneParameter.
2. `ERK12WidthEighteenSpreadCommonCentralTwoFalse` imports
   SpreadCommonOpeningOverrun, the preceding file, and
   ERKNativeCommonCentralFreeBudget.
3. `ERK12WidthEighteenSpreadCommonAllBegunResidualFlag` imports
   SpreadCommonScalarTransition (it does not depend on 1 or 2).

Pinned Lean 4.36.0 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`,
Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
passed in 1.774 s, 1.653 s and 1.723 s. All four printed
theorems use standard axioms only. Neither a complete
nonzero-numerator exclusion nor a width bound is asserted here.
