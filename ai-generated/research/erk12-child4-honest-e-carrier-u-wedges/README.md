# Carrier-u does not collapse the unshifted size-five span

In the unshifted old dense tape, scale clocks by the old
factor \(h\). Write \(w=u/h\) for the carrier clock
and \(x=f/h\) for the first true \(f\) clock; the
old raw/true \(e\) clock is 2. Use the six original
profile rows through order four selected in the script
to solve the entire primitive tape symbolically.

Let \(H_j(x)\) be the nine size-five deficits in sorted
tree order and let \(H_0\) be the bush deficit.
The two wedges with the honest \(e\) row are
\[
 H_0(2)H_5(x)-H_5(2)H_0(x)
       =-\frac{20}{3}x^2(x-2)^2(x-w)
\]
and
\[
 H_0(2)H_3(x)-H_3(2)H_0(x)
       =\frac{5x^2(x-2)^2}{3(w-1)}
          \bigl(-5w^2+4wx+6w-4x\bigr).
\]
If \(w\ne x\) the first is nonzero for the genuine
\(f\) clock. If \(w=x\), the remaining factor of the
second is \(x(2-x)\ne0\).
The ordinary dense-tape denominators exclude
\(w=0,1,2\). Hence merely varying the carrier cannot
collapse the rank at these two original honest stages.
The two exact factorizations come from the literal
rooted recursion, not from sampled ranks.

Replay with `python -B verify.py | cmp - replay.txt`.
