# The fixed six Boole rows cannot gain seven-old P4 rank slack

Keep the literal six Boole rows at
\(0,1/4,1/2,3/4,1,1\), and append **any** seventh causal
row at a real clock \(t\). Suppose a degree-four decoder \(D\)
reproduces \(P_4\) and decodes exact scalar profiles of every
true rooted stage vector through size five. The pure-old
residual span through size seven then has dimension at least
five. This is a rank statement for this old bank, not a
general seven-stage obstruction or a DIRK boundary.

Indeed let \(h=A c^2-c^3/3\). The two actual independent
vectors \(h,ch\) lie in \(\ker D\) by true size-four
and size-five profiles. They exhaust its dimension. On the
four dirty original Boole rows the height is live at four
distinct labels. Thus \(D(c^2h),D(c^3h)\) are independent
(the potential dependency would make a cubic vanish at four
distinct labels). Together with the actual pure bush residuals
of degrees five and six, they give four independent pure-old
directions. If their rank does not increase, any true
zero-scalar rooted combination through size seven must map
under \(D\) into the two dirty directions, by the two
higher leading degrees. Its original elementary vector then
lies in the sampled \(h P_3\) after adding the kernel.

This has several literal consequences for the seventh row.
Exact through-five decoding forces \(Ac=c^2/2\) and the
inherited affine ratios for \(Ac^3-c^4/4\) and \(Ah\);
the first six actual rows fix those coefficients on their
live heights. The preceding rank test forces the inherited
quadratics for \(Ac^4-c^5/5\) and \(A(ch)\), since any
seventh-only surplus could not be in \(h P_3\) while
vanishing on its four earlier dirty labels. This determines
the literal row on the seven independent columns
\(1,c,\ldots,c^4,h,ch\), for any given seventh height.
The true \(h^2\) comparison of size seven either forces
zero seventh height or forces its value to the unique cubic
through the four earlier dirty heights.

The executable solves each of those two literal cases.
For the zero height, the exact \(A(c^2h)\) surplus over
the inherited cubic dirty ratio is
\[
 \frac{t^3(t-1)^3}{384(5t^2-5t+1)} .
\]
Its nonvanishing is forced by the actual feature determinant.
With the required cubic height, the two true zero-scalar
tested inputs \(A(c^2h)\) and \(Ac^5-c^6/6\) have
surpluses, respectively, proportional to
\[
     36t^2-92t+55,\qquad 1508t^2-2460t+975
\]
times the same live feature factor
\((t-1)(2t-1)(4t-3)(4t-1)\). The quadratics have gcd one.
Thus the desired lower pure-old rank is impossible even if
the seventh tap was not originally chosen by the usual
one-parameter formula. This does not exclude a different
six-row old head, a different decoder duty, or a genuinely
dirty late folded cancellation.

    python3 -B replay.py
    sha256sum -c SHA256SUMS
