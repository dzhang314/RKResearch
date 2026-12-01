# Exact two central original transitions in the split event sequence

Select the literal one-row advances from `r+2` to `r+3` and
from `r+3` to `r+4` measured events under the genuine no-double
row premise. The physical counts and ordering are exact; across
the intervening equal-count plateau both finite event hulls have
their exact earlier values. At any one-row advance with a strict
count increment, the actual new clock is inserted in exactly one
hull and the other stays put.

Direct public import: `ERKNativeTwoClockEventThreshold`.
Lean 4.36.0 (611c117b), Mathlib fc4f59e5, direct `-j1` check 2.027 s.
Both endpoints use only `propext`, `Classical.choice`, `Quot.sound`.
