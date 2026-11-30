# An all-raw measured original fibre pays at most one relative read

Fix the physical prefix mask at cut and its actual clock fibre x. The original origin must be living. If all measured slots of x are raw, there is at most one direction in that measured row range modulo the exact raw core U. A measured vector with nonzero h-mass is corrected by one original raw h-active coordinate of that clock, which need not itself lie in the prefix. Its correction remains on the single original clock and preserves the living origin. If no such active coordinate exists, every masked vector is already in U.

In particular a true local E6 image whose rank exceeds the U image by two needs a living physical row at that clock in the measured prefix. This uses neither positivity nor rank-four, all-raw F5 or numerical model assumptions. It does not give global onto on the prefix. Endpoints: `measured_only_raw_fibre_capacity_one`, `measured_two_read_fibre_needs_living_row`. Main imports: `ERK12WidthEighteenPrefixTwoReads`, `ERKNativeTwoReadCapacity`, `ERK12WidthEighteenRawFibreFill`. Direct check 3.585 s.

Pinned module-style Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. With published and separately frozen direct predecessors on LEAN_PATH:

    lean -j1 -M2200 -o "$FRESH/ERK12WidthEighteenRawFibreOneDebit.olean" ERK12WidthEighteenRawFibreOneDebit.lean

Standard axioms only: propext, Classical.choice, Quot.sound. No compiler or numerical trust leaf.
