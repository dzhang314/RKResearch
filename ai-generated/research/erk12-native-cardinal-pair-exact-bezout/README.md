# Exact integer two-root Bézout for the fixed original Lobatto cardinal primitive

Divide the cleared cardinal numerator by its explicit factor 7t²; the remaining H₀ has degree at most four in either variable. Both s,t solve the literal scaled monic quintic D. The integer certificate checked in Lean is

    H₀(s,t) U(s,t) + D(s) V(s,t) + D(t) W(s,t) = 39021578228176054377082956876939264.

The integer target is the positive common denominator of the rational linear inverse in Q[s,t]/(D(s),D(t)); U, V and W contain 25, 26 and 20 monomials respectively. D(0)≠0 also gives t≠0. Thus on **all ordered pairs** of the actual scaled roots, including the off-diagonal, the full cleared cardinal primitive is nonzero in any characteristic-zero field. No real order or complementary-factor premise is needed. The independently verified mod-181 table is a separate arithmetic receipt, not a premise of the kernel proof here.

Regenerate with derive_bezout.py using exact SymPy integer/rational operations, then use the dependency-free Python checker and compare the Lean source with the deterministic generator:

    python replay_bezout.py
    python make_lean_bezout.py | diff - ERK12NativeCardinalPairBezout.lean

Direct pinned replay verified from source in 6.152 s, using Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Public import RKCert.ReviewedNative.GradedPrimitives; ordinary Ring and NormNum tactics. Use fresh first LEAN_PATH:

    lean -j1 -M2200 -o "$FRESH/ERK12NativeCardinalPairBezout.olean" ERK12NativeCardinalPairBezout.lean

The exact general ring identity reports only propext and Quot.sound; the characteristic-zero nonzero application additionally uses Classical.choice. No compiler axiom, modular field-lift dependency, ordinary RK order, or actual grid existence assumption enters this packet.
