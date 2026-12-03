# The first distinct ninth clock cannot be pure through seven

Use the eight literal old rows of the
[cubic-reverse rank-four emitter](../dirk14-order-six-cubic-reverse-rank-four-old/README.md).
This excludes **a distinct real ninth clock that is individually
pure through rooted size seven**. The ninth may still be dirty,
a repeated clock is not excluded, and the earlier eight rows
retain their exact positive profile receipt.

The divisor space is the actual \(F_6\), not a weighted
mean of stages. Its vectors vanish at the physical origin
and at the pure output-emitter coordinate, at numerical
clocks \(0,1\). On the six distinct proper seed coordinates,
including the physical zero-output row, it is the space of
evaluations of \(P P_2+\mathbb R U\), where
\[
   P(T)=16-120T+240T^2-140T^3,
   \qquad U(T)=\int_0^T sP(s)\,ds .
\]
Multiplying \(P\) by the nonzero stored scale does not
change the subspace.

A scalar \(p\in P_5\) has its first-eight evaluation vector
in \(F_6\) **if and only if** \(p\) is in the span of the
two polynomials
\[
                   Q=T(1-T)P,\qquad U.
\]
Indeed it must vanish at the two pure coordinates,
and on the six proper coordinates it equals a polynomial
in \(P P_2+\mathbb R U\). The latter polynomial has degree
at most five, so these six distinct equalities are a
polynomial identity. Now \(U(0)=U(1)=0\) and \(P\) is
nonzero at both endpoints. The quadratic coefficient
polynomial multiplying \(P\) therefore has the two
endpoint factors. Conversely both displayed polynomials
have the required values on all eight **physical** rows,
including the zero-output internal donor and the two
different coordinates at clock one.

Suppose the literal causal ninth row is pure through
size seven at clock \(t\), with self \(d\).
All original scalar child tests through degree five
then integrate to \(t\), and all original earlier \(F_6\)
inputs must be killed. For such input deviations the
ninth coordinate is zero by the very same purity
assumption. Thus the first-eight portions of the \(Q,U\)
reads make no contribution, and both original equations
require
\[
          dQ(t)=\int_0^t Q,\qquad dU(t)=\int_0^t U .
\]
There is no division by a putative self or by either
polynomial. With \(J\) the primitive from zero, their
exact necessary determinant is
\[
        JQ(t)U(t)-JU(t)Q(t)
        =\frac{32}{3}t^4(t-1)^4(7t^2-7t+2).
\]
The final quadratic is positive on the reals:
four times it is \(7(2t-1)^2+1\). The determinant
cannot vanish away from \(0,1\).
This is a literal first-clean check, not a no-go for
an intervening ninth rank-preserving dirty row or for
an unrelated old detector.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
