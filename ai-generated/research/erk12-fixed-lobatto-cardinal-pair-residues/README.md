# All ordered fixed Lobatto cardinal primitive residues modulo 181

The monic scaled quintic at s=132u splits at the five distinct nonzero labels 167,13,66,119,146 modulo 181. For each ordered pair (input excluded node, output target), clear 420 times the primitive of X times the synthetic quotient. All 25 residues are nonzero, including every off-diagonal pair. The displayed 5-by-5 exact table uses that order for both axes. Independent Python replays the quotient from the product of its four other roots and from descending synthetic division, and checks exact alternating rational signs of the original quintic at k/5, k=0 through 5. The separate typed scalar-field transfer and continuous root-grid proof are not included in this finite receipt.

    python replay.py
    lean -j1 ERK12LobattoCardinalPairs.lean

Standalone module-first Init checks passed on 4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1. The Lean theorem depends on no axioms. 4.36.0 uses its complete release sysroot without any Mathlib LEAN_PATH; a separately stripped sysroot lacked an Init auxiliary data file and was not used for the accepted check. No RK tableau, positivity assumption, or ordinary order transport enters the finite certificate.
