# The actual grade-four square excludes both seventeen-label extended bands

Let an original strictly explicit 25-stage Runge–Kutta tableau
have ordinary rooted order sixteen in characteristic zero or
\(103\). Use actual rooted grades equal to tree size minus one,
\(c=A\mathbf1,\ y=1-c,\ N=A^T,\ s=Nb-yb\), and
\(d=2N(yb)-y^2b\). Assume \(f_8=9,\ s=0\), an entirely
seed-supported \(E_8^\perp\) and seventeen distinct numerical
seed labels. Suppose it has one of the extended forms
\[
                  E_8^\perp=gK[Y]_{\le6}(y),\qquad d=gD(y),
\]
with \(D=1\), or \(D=Y-\xi\) for a numerical clock \(\xi\)
not among the seed labels. Here \(g\) is supported on exactly
the original physical seeds. Then the chart is impossible.
The last obstruction is the actual stagewise square of
a true pure grade-four column, not a polynomial chosen
outside the tableau. No zero \(d\)-pool premise is used.

## 1. Extract a genuine grade-four base

The
[extended physical reduction](../erk16-width25-eighth-nine-seed-only-extended-band-residual/README.md)
gives seventeen physical seeds, \(f_5,f_6,f_7=5,6,7\), and
a rank-two numerator trace on \(F_5\), with basis \(Q_0,YQ_0\).
Here the numerator of an original vector \(w\) means the
physical restriction of \(D(y)w\) to the seed rows.
The common fifth seed kernel \(U\) has rank three
and is \(Y\)-invariant by the true sixth-grade clock span.
In the polynomial form \(D=1\), the same physical reduction
earns \(\deg Q_0=5\), not merely an upper bound.

The actual \(F_4\) numerator trace lies in the base line
\(K Q_0\). Indeed \(YF_4\subseteq F_5\), and the mark
of a numerator containing a nonzero \(YQ_0\) term has
a larger degree than every element of the \(F_5\)
numerator space. This is a comparison through degree
seven, separated on seventeen actual numerical labels.
If \(F_4\) had zero trace it would equal the
rank-three invariant \(U\), because \(f_4\ge3\).
The [paid incoming Hermite gain](../erk-native-paid-forward-primitives-and-hermite/RKPaidForwardHorizonPrimitives.lean)
into an invariant \(F_4\), from \(F_3\), then gives
\(f_4\ge f_3+2\ge4\), a contradiction. Thus there
is an actual \(w_0\in F_4\) with numerator \(Q_0\).

## 2. Its actual square cannot belong to the earned seed trace

By the
[original rooted pure product theorem](../../lean/RKCert/ReviewedNative/GradedProducts.lean)
the physical pointwise square \(w_0^{\odot2}\) lies
in \(F_8\subseteq E_8\).
The [seventeen-label numerator restriction](../erk16-width25-eighth-nine-seed-only-seventeen-numerators/README.md)
has determined the entire \(E_8\) restriction on
these original seed rows.

* In the polynomial form the restriction is exactly
  \(K[Y]_{\le9}(y)\). The actual square has seed
  restriction \(Q_0(y)^2\), of degree exactly ten.
  It cannot agree with a degree-nine polynomial
  on seventeen distinct labels.
* In the divided form the restriction is exactly
  \(K[Y]_{\le9}(y)/(Y-\xi)\). The actual square
  has the pointwise seed read
  \(Q_0(y_i)^2/(y_i-\xi)^2\). If this were in the
  displayed restriction, multiplication by the
  actual nonzero denominators would give
  \[
                     Q_0(y_i)^2=(y_i-\xi)P_9(y_i)
  \]
  at each seed, for some degree-at-most-nine
  polynomial \(P_9\). This is a comparison through
  degree ten and hence an exact polynomial identity.
  Evaluating the identity at \(\xi\) forces
  \(Q_0(\xi)=0\), contrary to the earned nonzero
  numerator there. The latter guard follows
  from the [ordinary fifth-fit exclusion](../erk16-width25-eighth-nine-seed-only-sixteen-physical/README.md):
  if \(Q_0\) contained \(Y-\xi\), the actual
  two consecutive fifth fits would both be
  ordinary polynomials of degree at most five.

Thus neither of the two original extended bands
can survive at seventeen numerical labels.
The scalar arithmetic used to reach these
narrow physical hypotheses is only that of the
cited characteristic-zero and \(103\) reductions.
The square comparison itself uses just the
actual graded product and separated seed labels.
