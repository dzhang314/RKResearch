# The cancelled-mass radical five has no separated sixth row in its one-H flag

The [five actual radical reverse rows](../dirk14-degree-seven-cauchy-zero-whole-pool-radical-five/README.md)
remain a verified partial construction. This separate local
obstruction uses the original \(D_0,\ldots,D_4\) and \(MG\)
comparisons, not a proposed late scalar filler or any
unmatched high-profile assumption. It keeps the one-H,
two-G-site head, and does not rule out a change to its
first three marked profiles.

Keep the eight distinct new physical labels of the
degree-seven fold: a sole off origin, three proper
shared labels \(a,s,z\), and four proper off labels.
The actual first five reverse clocks are \(0,a,s,z,x\).
Both old and new weights at each of \(s,z\) are
individually live, with their whole pools zero, as in
the predecessor. The only \(H=D_2\) height of the built
prefix is at \(a\). The original \(G=MH\) has its two
nonzero proper donor heights at \(s,z\) besides the
possible \(a\) value; the first pure row at \(x\) is
already checked. The following proof works independently
of individual signs and of the future off clock values.

## The required original sixth reads are forced

By the original \(BP_6\) tests, \(W_{12}\) is supported
on the three shared coordinates, since all five off
numerical labels including origin separate at this
grade. Hence \(D_0,D_1\) vanish globally: they lie in
\(W_{12}\) and their full actual shares have already
been built and are zero there. The \(BP_5\) test
likewise confines \(H\) to the three shares, so all
its future values are zero. It remains local at \(a\).

The literal physical first origin row is zero.
Its zero-coordinate mask \(L\) is preserved by the
actual lower transpose \(M\) and by \(X\).
The original \(BP_3\) tests separate the **four**
proper off rows after this mask, hence \(W_9\cap L\)
is supported on the three shares. In particular
\(D_3,D_4,MG\) have zero value at every proposed
proper off receiver: \(D_3\in W_{10}\), \(D_4,MG\in
W_9\), and all are in \(L\) by the literal origin.
The true \(MH\) also vanishes there. Thus a separated
sixth proper off clock \(y\) requires the actual
scalar primitive through degree four and the
original \(MH=MG=0\).

## Literal donor calculation at every separated \(y\)

Normalize clocks by the earned nonzero \(x\) and
reverse row coefficients by the same factor. In
these units the two actual \(G/w\) values at the
two G sites are proportional, with a common nonzero
factor, to
\[
      k_s=s^3(2z-s),\qquad k_z=z^3(2s-z),\qquad
      s=(6+\sqrt6)/10,\quad z=(6-\sqrt6)/10 .
\]
This is the true preceding \(D_3/G\) identity, with
both denominators guarded. Since \(H\) is
nonzero only at \(a\), \(MH(y)=0\) forces its tap
at \(a\) to vanish. The other five actual taps
are therefore exactly the scalar \(P_4\) row
on the distinct physical donors \(0,s,z,1,Y\),
where \(Y=y/x\).

Let \(J\) denote the primitive from zero to \(Y\).
The genuine \(s,z\) taps are
\[
 A_s=\frac{J[T(T-z)(T-1)(T-Y)]}
              {s(s-z)(s-1)(s-Y)},\qquad
 A_z=\frac{J[T(T-s)(T-1)(T-Y)]}
              {z(z-s)(z-1)(z-Y)} .
\]
No future input to either \(a\) or an off row
contributes to the marked comparison: the \(a\)
tap is zero and all off \(G\) values are zero.
The replay directly factors the **undivided**
numerator of the actual \(MG\) condition, and its
guarded ratio is exactly
\[
                A_s k_s+A_z k_z
             =\frac{9Y^3(Y-1)^3}{100(Y-s)(Y-z)} .
\]
A separated proper sixth is different from \(0,1,s,z\).
All displayed denominators are live and the numerator
cannot vanish. Thus no sixth row of the exact prefix
exists in this chart. The result does not assume that
the fifth self is nonzero, and does not constrain a
different true \(H\) distribution at the earlier
shared sites.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
