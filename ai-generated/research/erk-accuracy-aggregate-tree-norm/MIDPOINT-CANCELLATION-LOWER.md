# Stage-cost lower bounds for small-cancellation midpoint extrapolation

The stage-count cost of making the output coefficient norm approach
one is not merely an artifact of the preceding construction.
Within the merged-origin midpoint extrapolation architecture, bounded
output cancellation requires quadratically many stages, and vanishing
cancellation requires strictly more. In the small-cancellation regime
the lower and upper bounds match in order of growth.

**Theorem.** Consider m distinct positive integers
\(j_1<\cdots<j_m\), with m at least two, and the order-\(2m\)
midpoint extrapolation rule using substep counts \(2j_i\).
Let \(B=\|\mathbf b\|_1\) be the norm of the *actual* merged
tableau output vector and \(s=1+2\sum_i j_i\) its width.
For every \(1\le t<m\),

\[
 (B-1)(j_m^2-j_t^2)\ge \frac32(m-t)^2j_t^2.
\]

In particular B is strictly greater than one, and

\[
 s\ge 1+m(m-1)+
 \sqrt{\frac{6}{B-1}}\left\lfloor\frac{m^2}{4}\right\rfloor .
\]

For p=2m, any tolerance \(0<\delta\le1\) imposed on the excess
\(B-1\) requires \(s=\Omega(p^2/\sqrt\delta)\).

## Proof

The extrapolation weights satisfy

\[
 \sum_{i=1}^m w_i P(j_i^{-2})=P(0)
 \qquad(\deg P<m).
\]

Consequently every such polynomial whose absolute value is at most one
on the nodes gives the lower bound
\(\sum_i|w_i|\ge|P(0)|\). Choose \(a=j_m^{-2}\), \(b=j_t^{-2}\)
and \(d=m-t\). The polynomial

\[
 P(X)\coloneqq
 \prod_{i<t}(1-j_i^2X)\,
 T_d\!\left(\frac{b+a-2X}{b-a}\right)
\]

has degree m−1, where \(T_d\) is the first-kind Chebyshev polynomial.
At each of the omitted nodes \(i<t\) the product vanishes; at the
remaining nodes each product factor lies in [0,1] and the Chebyshev
argument lies in [−1,1]. Thus it is a valid certificate.
Writing \(K=\sum_i|w_i|\), we get the sharper real inequality

\[
 K\ge T_d\!\left(1+\frac{2j_t^2}{j_m^2-j_t^2}\right)
 \ge 1+\frac{2d^2j_t^2}{j_m^2-j_t^2}.
\]

The last inequality uses \(T_d(x)\ge1+d^2(x-1)\) for x≥1.
It follows independently of trigonometry: the recurrence gives
\(T_{n+1}-T_n=(T_n-T_{n-1})+2(x-1)T_n\), so the successive
differences are at least \((2n+1)(x-1)\). The interval bound also
has a purely algebraic proof: the recurrence preserves
\(T_n^2+T_{n+1}^2-2xT_nT_{n+1}=1-x^2\).
Completing the square gives \(|T_n|\le1\) for |x|<1;
the endpoints follow from the recurrence. All finite inequalities
therefore hold over ordered fields, not only the reals.

It remains to transfer this bound to the actual tableau. The
nonnegative output of each unit branch sums to one. Its fraction
assigned to the shared origin is \(a_i=1/(4j_i)\le1/4\).
No other stages are shared. Therefore

\[
 B=\sum_i(1-a_i)|w_i|+\left|\sum_i a_iw_i\right|
 \ge 1+\sum_i(1-a_i)(|w_i|-w_i)
 \ge 1+\tfrac34(K-1).
\]

This proves the finite lower inequality. Since \(j_t\ge t\),
choose t maximizing t(m−t), and add the contribution
\(2\sum_{i<m} j_i\ge m(m-1)\) to the width.

## Matching regime

The [rounded reciprocal construction](BOUNDED-MIDPOINT-GRIDS.md)
has \(B-1\le24/L^2\) and
\(s=O(p^2(L+\log p))\). Given an excess norm tolerance δ,
take \(L=\max(2,\lceil\sqrt{24/\delta}\rceil)\).
Together the two results show

\[
 \Omega(p^2/\sqrt\delta)\le
 s_{\rm midpoint}(p,\delta)\le
 O\bigl(p^2(\log p+1/\sqrt\delta)\bigr).
\]

Here the minimum is over distinct integer grids of the stated
architecture containing m=p/2 branches, using the shared origin
and no other sharing. In particular if \(\delta=O((\log p)^{-2})\),
the minimum width is \(\Theta(p^2/\sqrt\delta)\).
This includes the earlier logarithmic grid with norm tending to one.
For fixed δ there remains a logarithmic gap; the present argument
neither proves nor rules out a quadratic-width bounded-cancellation
grid. It also does not establish a bound for arbitrary ERK methods,
or for extrapolation with a different sharing architecture.

The generic polynomial dual certificate and shared-stage gap
inequality are Lean-certified. The interval and growth bounds for the
Chebyshev polynomials, together with the generic masked certificate,
are also Lean-certified in `ExtrapolationChebyshev.lean` over ordered
fields. The full finite inverse-square tail inequality, including the
shared-stage cancellation correction, is certified by
`inverse_square_tail` (in the same module). It takes the moment
identities and a partition into masked and interval nodes as hypotheses.
The subsequent integer-width and asymptotic conclusions are written
mathematical proofs, with exact rational
certificate checks in `midpoint_cancellation_lower.py`.
