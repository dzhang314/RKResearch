# Strict SDIRK7 A/A: both neighboring seed guards are earned

This packet removes the head index 1 and rear index 6 nonzero-seed
hypotheses from the literal guarded A/A obstruction (indices zero-based).
It also proves that a nonzero physical weight at index 0 yields a
visible original weighted quadratic seed. The new actual joins start
from original `HasOrder 7 A b`, not a reversed ordinary-order premise,
and do not impose distinctness between or outside the banks.

## Exact support and single-contact argument

Normalize \(B=A/\gamma\), \(z=\gamma^{-1}\), \(x=B{\bf1}\), and
\(g=2Bx-x^2\). Denote the first forward and reflected gaps by \(u,v\),
and let \(\kappa(t)=1+2t-t^2\). The native forward seed-clock law
shows that when \(\kappa(u)=0\), the seed \(g\) is supported only on
\(x=1\). On the visible branch the last physical seed is nonzero;
the paid endpoint then gives \(z=2\). The different penultimate
clock forces \(g_6=0\); comparison with the actual adjoint
quadratic row at 6 gives \(\kappa(v)=0\).

Conversely a zero \(\kappa(v)\) pins the *actual* adjoint quadratic
row to reflected clock 1. Since \(b_0g_0\ne0\) and the original
adjoint and weighted seed rows are proportional, this fixes
the first original clock. The distinct second original clock
has adjoint value zero, and \(b_1\ne0\) forces its original seed
zero. This implication uses only the two actual head weights and
no other distinctness hypothesis.

At \(z=2\) with both \(\kappa\)'s zero, the two native A-profile
coefficient vectors reduce exactly to
\((3t+1,\ 1-2t,\ t-2)\). The first of the paid crossing
contacts already gives
\[
  315 Q(2,u,v)=-\bigl(481uv+613(u+v)+391\bigr).
\]
The spacing roots are equal or sum to 2. In the first case the
numerator is \(4(547u+218)\), nonzero at a \(\kappa\)-root;
in the second it is \(1136\). This retains coincident stride
roots and does not divide by the middle pivot. It applies over
characteristic-zero fields, in particular the reals. No finite
compiler leaf is used for this entire argument.

## Native replay and remaining hypotheses

The standard-only `actual_all_live_AA_no_order_of_third_reads`
consumes the same literal arithmetic replays as the earlier
[complete A/A fibers](../strict-sdirk7-native-aa-complete-fibers/README.md).
It still requires both nonzero near taps, all eight weights
nonzero, both actual third-bank seeds nonzero (indices 2 and 5),
and neither first normalized gap equal to 1 or 2. Visibility and
the two adjacent seeds are conclusions, not premises. This is
not yet a native theorem with all physical branches removed.

The separate optional `actual_all_live_AA_no_order_compiled_of_third_reads`
uses exactly the same 34 listed native compiler leaf axioms
as the predecessor's optional endpoint; there is no new one.

Compile the three module-style files in order:
`SDIRKSevenAAKappaZero`, `SDIRKSevenAAKappaEndpoint`,
and optionally `SDIRKSevenAAKappaEndpointCompiled`. With the
predecessor Mathlib/native dependency tree on `LEAN_PATH`,
single-thread direct invocations passed on pinned Lean 4.36.0
(`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, with `-j1 -M2200`.
The first two print only the standard axioms. These modules import
Mathlib and are not stock-Init standalone source.
