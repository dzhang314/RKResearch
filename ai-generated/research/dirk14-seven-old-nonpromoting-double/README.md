# Seven actual old rows with two nonpromoting size-six restore modes

This is a distinct 7+13 architecture for the width-twenty
DIRK14 question. Its decoder is **degree four** and exact
on all actual profiles through size five. Neither the
[degree-five seven-old obstruction](../dirk13-14-seven-old-decoder-obstruction/README.md)
nor the boxed two-mode span \((B_2^2P_1)'\) applies.
The actual first forward new row restores two modes by
its only self coefficient. It cannot be promoted to a
degree-five first-eight decoder. This is an ingress, not
a scalar attachment or an ordinary DIRK14 tableau.

Use the six physical Boole head rows of
[the old copy model](../dirk14-nine-old-latest-clean-restore/README.md)
and append the true seventh at \(t=-1\), with the
existing actual scalar and marked read formula. Let the
six initial stages' distinct scalar hull be \(M_5\).
The seventh branch is recovered from the inverse of
\(P_4+\langle h,xh\rangle\) evaluation, which gives
\(D_7\). Both integrated old copies, at \(0,1\), are
literal evaluation and integration rows of this decoder
on arbitrary old stage vectors.

Write \(B_2=x(x-1)\). Let \(P,Q\in P_4\) interpolate
\((x-1)h,(x^2-1)h\) on the five distinct original labels.
Set \(\beta=M_5(t)/[(t-1)h_t-P(t)]\) and
\[
 \sigma_0=x^5-D_7(x^5),\qquad
 \sigma_1=D_7(x^2h).
\]
These are polynomials; \(D_7\) acts on the corresponding
literal stage vectors. On the original six stages
\(x^5\) is represented by \(x^5-M_5\); at the seventh
its only extra feature is \((x-1)h-P\). Hence
\(\sigma_0=M_5+\beta P\). Similarly
\(\sigma_1=Q-\beta_1P\), with
\(\beta_1=[(t^2-1)h_t-Q(t)]/[(t-1)h_t-P(t)]\).
All denominators are guarded. The three actual primitive
quotients by \(B_2^2\) are
\[
 \frac{JM_5}{B_2^2}=\frac{32x^2-32x+9}{192},\quad
 \frac{JP}{B_2^2}=\frac{2x-1}{12},\quad
 \frac{JQ}{B_2^2}=\frac{96x-47}{384}.
\]
In particular the discriminant of \(J\sigma_0/B_2^2\)
is \((8\beta^2-1)/288\).

Choose \(\beta=\sqrt2/4\), which specifies \(h_t\) by
the displayed feature relation. Then for
\(a=1/2-\sqrt2/8\),
\[
                   J\sigma_0=B_2^2(x-a)^2/6 .
\]
Thus \(\sigma_0(a)=J\sigma_0(a)=0\) off both old copies.
The independent second mode has both
\(\sigma_1(a),J\sigma_1(a)\ne0\) in the actual field.
Use the first forward new diagonal
\(d=J\sigma_1(a)/\sigma_1(a)\) and literal row
\(A v=JD_7(v_{\rm old})(a)+d(v_a-D_7(v_{\rm old})(a))\).
It restores **both** actual size-six defects. The
quadratic-field replay computes every one of the 200
actual rooted elementary stage evaluations through
size eight, and shows the exact cumulative grade-six
defect rank is two with basis \(\sigma_0,\sigma_1\).
The first new row is exact through size seven. The
grade-seven polynomial residuals span all \(B_2P_4\),
and shallow grade-eight residuals span all \(B_2P_5\).
No membership is inferred from rank of arbitrary input
features alone.

If the scalar mode had \(\sigma_0(a)\ne0\), a first
new self restore would permit ordinary promotion by
that mode into a degree-five decoder. It cannot here:
the nonzero old scalar-degree-five sample
\(\sigma_0(c)\) belongs to the two-dimensional actual
grade-five defect space (the true kernel of \(D_7\)).
At the first new coordinate its value is zero, as
are all true grade-five defects. The nonzero P5 sample
therefore survives in the grade-five defect space
on the augmented **eight** stages. Exact recovery of
every P5 polynomial while killing those actual
defects is impossible, not merely blocked by a chosen
formula's denominator.

For a later candidate second-forward coordinate \(x\)
in old units the two-mode repair pivot is
\(-\sigma_1(a)\sigma_0(x)\). This expressly excludes
all five real roots of \(\sigma_0\), not just \(0,1,a\).
The remaining two are the roots of
\(3x^2-2(a+1)x+a\), since
\(\sigma_0=B_2(x)(x-a)(3x^2-2(a+1)x+a)/3\).
The exact old example has a live pivot at \(x=2\).
For an actual physical second-forward candidate of
forward clock \(r\) and old scale \(s\), use the true
\(x=r/s\); if using reflected \(X\), this is
\(x=(1-X)/s\). Reusing an old or stationary point
without this guard would not repair both restores.

With thirteen late rows and just one proper repeat,
there can be eleven visible proper scalar sites.
The shallow true grade-eight law permits a genuine
affine \(H\) barycentric numerator on those sites:
multiplying it by \(P_8\) has degree at most nine,
so the eleven-site leading-cardinal cancellation
still gives \(H\perp B_2P_8\). Whether this actually
moves an independent high debt requires a **separate
scalar plus literal row** calculation. It is not
implied by the degree budget here.

    PYTHONDONTWRITEBYTECODE=1 python old.py | diff - replay.txt
    sha256sum -c SHA256SUMS
