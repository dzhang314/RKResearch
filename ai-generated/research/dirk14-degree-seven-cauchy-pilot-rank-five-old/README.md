# Two nonuniform twelve-old rank-five banks from a literal Cauchy pilot

This is a positive exact **old-only** construction with two real
embeddings. It changes the first eight old donor rows, not simply
the ninth of the uniform half-trapezoid frame. Each embedding
provides twelve actual triangular rows, five measured clean
copies (two pure through size eight), a live \(P_7+F_6\)
decoder, and exactly one genuine size-seven discrepancy
direction beyond \(F_6\). The extra size-seven direction
has the two true clock pads needed for the \(BP_2\) decoder
span. No late weights, scalar attachment to another bank,
or ordinary DIRK order-fourteen result is claimed.

## Seven real old source rows and the literal pure eighth

Take the nonuniform rational seven-stage Cauchy seed from
the [ordinary order-seven
construction](../../upper-bounds/rational/dirk_rational_seventh_order_endpoint_christoffel_seed_and_true_nonlinear_shared_pole_20261123.md),
with actual clocks
\[
           (0,3,4,8,10,13,14)/14
\]
and the zero choice of its optional central direction.
The companion construction gives its actual primal
and reflected dual degree-two equations with cubic
defects. Here they are reconstructed from rational
Vandermonde solves on the same individual rows and
columns. Its signed weights are the seven-node
cardinal integrals, including the exact origin mass
\(1/16\); the literal seed checks all 85 ordinary
rooted weights through size seven. Append its actual
discrete output as row eight at \(1\), with self zero.
Its true stage profiles then reproduce the evaluation
at \(1\) through rooted size eight, independently
rechecked below. The seed's physical seventh clock
is also \(1\), but its dirty stage is not identified
with this eighth row.

## Both physical ninth rows over the same quadratic field

At the actual exterior clock \(r=-46/63\) let
\(\beta\) be the seed weights and \(C_r=\beta/(c-r)\)
coordinate by coordinate. On \(P_5\), the four
original lower evaluations are
\[
      E_0,\ E_1,\ P\mapsto\int_0^1 P,\
                         P\mapsto\int_0^1 cP.
\]
Their kernel is spanned by
\(X(X-1)(5X^2-5X+1)\) and
\(X(X-1)(14X^3-21X^2+9X-1)\).
The ninth construction is governed by the two
actual evaluations of
\[
      F=E_r-v C_r,\qquad
      L=J_r-v C_r J ,
\]
where \(J\) is the primitive from zero and \(J_r\)
its value at \(r\). On the two kernel polynomials
the literal determinant of \(F,L\) is quadratic
in \(v\), with discriminant
\(529157130457/506440367892900>0\).
For either of the two distinct real roots the
first \(F\) value is live, and the actual self
\(\sigma=L(Q_0)/F(Q_0)\) is determined. The linear
functional \(L-\sigma F\) on \(P_5\) is the actual
combination \(Z\) of the four lower evaluations.
Set \(\eta=v C_r\) on the first seven and zero on
the eighth. The literal ninth row is
\[
     \big(\eta A_{\le8}+Z-\sigma\eta,\ \sigma\big).
\]
All six scalar selector comparisons, row sums,
the two distinct live self entries and the actual
triangular forms are checked exactly. Each
embedding uses **one** of these real rows at the
ninth position; the other embedding is not an extra
donor. No signed mean of the two pilots is used.

Both arithmetic embeddings are implemented in the
single exact quadratic field. For every actual
rooted tree through size seven, with defect vector
defined by subtracting its true monomial model,
the ninth defect equals \(\eta\) applied to the
original first-eight defects. The replay tests all
85 individual comparisons on each actual branch,
not only linear clock words. This is the exact
nonlinear contrast of the
[original pilot proof and
replay](../../upper-bounds/rational/dirk_rational_seventh_order_endpoint_christoffel_seed_and_true_nonlinear_shared_pole_20261123_replay.md).
Consequently the physical ninth does not add an
independent high print direction at size seven.

## The literal twelve-row decoder and actual measured guards

The rooted discrepancy ranks through sizes
\(1,\ldots,7\) are \(0,0,0,1,3,4,5\) in both
embeddings. A basis for \(F_6\) is selected from
the original rooted deviations; no monogenic
or uniform-branch basis is imposed.
On the first nine the actual \(P_5+F_6\) rank
is nine. Append clean rows at \(1/8,1/3,9/10\),
each using the inverted first-nine-plus-self
square and zero taps to the earlier appends in
this exhibited witness. The true actions are
\(JP_5\) and zero on all four actual \(F_6\)
generators. The final \(P_7+F_6\) decoder has
rank twelve. Both entire matrices check all 200
original rooted profiles: five measured copies
pure through seven, and the origin and eighth
pure through eight.

For each genuinely different ninth, take the
actual cubic defect \(h=Ac^2-c^3/3\). Then
\(d=c^3h\) is the actual nonzero \(F_7/F_6\) class,
and \(F_6,d,cd,c^2d\) has rank seven on the actual
first nine. The measured zero values of these
three inputs make their decoded polynomials span
\(BP_2\), where \(B\) is the five-clean-label hull.
The true \(c^7\)-coefficient of the decoding of
\(d\) is live. Both \(\rho_6=Ac^6-c^7/7\) and
\(Ad\) have nonzero measured values on the
appends and zero inherited pure values.

Separately at these displayed clocks the genuine
earlier-clean correction coefficient for enforcing
the first measured \(Ad/\rho_6\) ratio on the second
row is live, and leaves its solved sixth amplitude
live. The two actual earlier-clean correction vectors
for the final append have a nonzero \(2\times2\)
determinant. These checks use actual input differences
on the earlier pure rows against the genuine low
square of the receiving row. They establish available
independent old output controls, not that a particular
weighted late rule or chosen proportional target has
been attached. The actual displayed twelve-row witness
keeps the uncorrected causal squares above.

## Exact replay

The historical seed and contrast are pinned for source
provenance; the script independently implements them
with rational and algebraic-number-field arithmetic.
The only executable predecessor supplies the same
original tree enumeration.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
