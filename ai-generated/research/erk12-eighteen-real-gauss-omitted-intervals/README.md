# Independent exact real enclosures for shifted-L6 omitted primitives

Put D = 10^12. The six disjoint open root boxes are
(a/D, (a+1)/D) in increasing order, where

    a = 33765242898, 169395306766, 380690406958,
        619309593041, 830604693233, 966234757101.

All boxes lie strictly between zero and one, and the exact rational
endpoint signs of shifted Legendre six alternate +/-, -/+, and so
forth. Continuity and degree six therefore give precisely one real
root in each box and no omitted roots. This mathematical argument
does not assume a numeric ordering of the six physical stage labels.

For each selected target box x, enumerate every subset of at most
four of the other five boxes. If P(X) is the product of the selected
monic linear factors, exact interval arithmetic proves
|J[X P](x)| > 1/100000 for all 186 choices. For ascending coefficients
p_k of P, the primitive is x^2 times the Horner value of
sum p_k x^k/(k+2). The finite Lean receipt evaluates sixty times
that expression with integer intervals and a common denominator to
avoid rounding or floating point. The per-target positive/negative
counts are (16,15), (15,16), (16,15), (16,15), (18,13), (24,7).

This is a direct real-only alternative to the earlier split-193
symmetric modular receipt. The native interval arithmetic certificate
does not yet interpret its enclosures in Real or derive the actual
stage cut. Those transfers are separate.

Run python3 replay.py for independent exact Fraction enclosures.
The Init-only module passed single-thread stock Lean 4.34.1,
4.35.0, 4.36.0 (full standard Init sysroot), and 4.37.0-rc1.
Its theorems only use standard axioms: propext on the older runtime,
and propext, Classical.choice, Quot.sound on the latter three.
There is no compiler-decision axiom.
