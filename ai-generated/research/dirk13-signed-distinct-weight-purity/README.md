# Signed distinct-weight purity in real order thirteen

Let an ordinary real Runge–Kutta tableau have rooted order at least
thirteen, with m nonzero-weight physical stages at pairwise distinct
numerical clocks. No assumption on the sign of the weights, or on the
clocks of weight-zero stages, is made. If v is a genuine pure
(zero ideal polynomial) stage profile of grade d≤6 and

    m+2d ≤ 20,

then v vanishes at every nonzero-weight stage. Triangularity is not
needed for this statement. The cutoff is a sufficient purity test,
not a new minimum-stage result.

Write the original signed weights at those stages as b_i, their
clocks as x_i, and L(X)=∏_(i=1)^m (X−x_i). Use the ordinary rooted
moment consequences on the *physical profiles*

    sum b_i v_i x_i^k = 0       for 0≤k≤12−d,
    sum b_i v_i² x_i^k = 0      for 0≤k≤12−2d.

The first pairs v with a clock monomial. The second pairs the
coordinatewise product of two copies of v with a clock monomial.
The grades are at most twelve and the ordinary scalar companion is
zero in both cases. These sums use b_i, not absolute or modified
weights.

For distinct sites, the functionals annihilating polynomials through
degree s have the form R(x_i)/L'(x_i) with deg R≤m−s−2. This is the
top-coefficient Lagrange formula and the matching Vandermonde rank. If
m−s−2<0, then P_s already spans all evaluations, so the only such
functional is zero. Apply this first at s=12−d. If m−14+d<0,
the first moment family gives b_i v_i=0 directly, and every b_i
is nonzero on this list. Otherwise there is an R with

    b_i v_i = R(x_i)/L'(x_i),       deg R≤m−14+d.

Multiply this equality by v_i and apply the same formula to the
second moment family. It gives

    R(x_i) v_i = Q(x_i),            deg Q≤m−14+2d.

If its degree bound is negative the same full-rank convention gives
R(x_i)v_i=0. Equivalently take Q=0 in that branch. In the other branch
the stated hypothesis gives deg Q≤6 and deg(RQ)≤12−d, since

    (m−14+d)+(m−14+2d) ≤ 12−d.

The paid linear moments of v applied to RQ show

    sum b_i Q(x_i)² = sum b_i v_i R(x_i)Q(x_i) = 0.

Now exact scalar quadrature through degree twelve identifies the
left side with the ordinary *positive real integral* ∫₀¹ Q². Thus
Q is the zero polynomial, even though the original quadrature
weights can have either sign. On every site either R(x_i)≠0 and
R(x_i)v_i=0 forces v_i=0, or R(x_i)=0 and the first barycentric
identity forces v_i=0.

In particular grade-five errors are pointwise invisible at all
weighted stages whenever m≤10, and grade-six errors whenever m≤8.
With nine distinct weighted stages the signed-origin construction's
grade-six live direction is therefore the first possible grade
allowed by this test. The proof does not cover arbitrary repeated
weighted clocks with unequal stage profiles.
