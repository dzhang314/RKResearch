# A changed real density with both primitive bands and degree-thirteen scalar rule

This is an exact positive **scalar/primitive attachment** for
investigating a different 12+8 degree-seven fold after the
[fixed four-old-site obstruction](../dirk14-degree-seven-half-trapezoid-local-origin-four-old-cap/README.md).
It is not an old donor bank, a reverse matrix construction,
an ordinary-order claim, or a stage-bound improvement.

There is a real monic sextic \(\mu=X(X-1)Q_4(X)\) with four
simple interior quartic roots, in
\[
       (.417,.418),\quad(.615,.617),\quad
       (.800,.802),\quad(.937,.938).
\]
Both true primitive shape bands for \(P_4,P_5\) hold at this
density with a live three-moment pivot. Its independent
penultimate-clock contact has a real double root
\(t\in(.28779,.28780)\), strictly below all four of those
labels. Six earlier proper clocks can be added, including
this penultimate one, so that the twelve distinct numerical
sites carry a live signed scalar rule exact through degree
thirteen. No orientation is being promoted to a physical
method.

## Exact finite recurrence and real construction

Write \(m_j=\int_0^1\mu(X)X^j\,dX\). Construct the density
to satisfy the finite Beta moment recurrence
\[
               m_{k+1}=\frac{t(k+1)}{k+1+n}\,m_k,
                              \qquad 1\le k\le6 ,
\]
with \(t>0,n>0\). This is a recurrence on the stated finite
moments of a signed polynomial density, not an equality of
measures or an assumption about \(m_0\).

Use the basis \(X(X-1)L_i(2X-1)\) for \(0\le i\le4\),
where \(L_i\) is the ordinary Legendre polynomial. Its
seven-by-five moment matrix \(T\), in degrees \(1\) through
\(7\), is rational. The first five rows are invertible by
exact arithmetic. Starting with \(m_1=1\) temporarily,
the recurrence provides moments \(1,\ldots,7\). Recover
the five polynomial coefficients from the first five
moments, then require the sixth and seventh actual moments
to equal the recurrence values. These are **two** real
rational equations in \((t,n)\).

The replay gives an outward sup-contraction in radius
\(10^{-96}\) about the explicitly supplied rational
centers. Its derivative norm is below \(10^{-75}\) and
its center displacement is bounded by
\(10^{-121}\). In particular the rational preconditioner
is invertible (the derivative is strictly less than one),
and the fixed point solves the two original equations.
The leading Legendre coefficient before normalization
is between \(-50\) and \(-49\); the corresponding leading
polynomial coefficient is seventy times it. Divide by
this guarded constant to make \(\mu\) monic. The exact
finite moment recurrence is homogeneous and survives it.
Strict signs in four disjoint, narrow rational intervals
certify the four real quartic roots and their simplicity.
All of the calculations use rational polynomial moments
and outward real arithmetic.

## Both primitive bands and actual penultimate scalar contact

For \(q\in XP_4\), let \(F_j(q)=\int\mu X^j q\) and
\(Jq(X)=\int_0^Xq(Y)\,dY\). On the monomials \(q=X^k\),
\(1\le k\le5\), the finite recurrence gives
\[
\begin{aligned}
 \int\mu Jq&=(tF_0(q)-F_1(q))/n,\\
 \int X\mu Jq&=
  \bigl(t^2 F_0(q)+t(n-1)F_1(q)-nF_2(q)\bigr)/(n(n+1)).
\end{aligned}
\]
These can be checked by substituting the two consecutive
moment ratios and clearing the positive denominators.
They hold by linearity on all of \(XP_4\). The original
three functional moment pivot on \(X,X^2,X^3\) is
nonzero by the outward check. Thus the monic
\(P_4=X^4+\text{terms in }XP_2\) and
\(P_5=X^5+\text{terms in }XP_2\), uniquely chosen to
annihilate \(F_0,F_1,F_2\), annihilate both primitive
functionals as well.

For the fifth-row scalar contact in the original
degree-seven fold, set \(u_j(x)=m_{j+1}-xm_j\).
Its moment determinant on \(X,X^2,X^3\) has rows
\[
 (u_1,u_2,u_3),\quad(u_2,u_3,u_4),\quad
                         (u_2/2,u_3/3,u_4/4).
\]
The first two are \(F_1-xF_0,F_2-xF_1\) on that
basis. The third is the second primitive functional
minus \(x\) times the first. Substitution of the
displayed identities gives its determinant exactly
\[
 \det\!\left[m_{i+j}\right]_{0\le i\le2,\ 1\le j\le3}
                        \frac{(x-t)^2}{n(n+1)} .
\]
Thus its required penultimate zero is **exactly** the
double root \(x_6=t\), not a small residual or a
sign-crossing approximation. This is the scalar
contact, not ensuing chronological marked actions.

## A complete numerical scalar attachment

Take \(x_1=.02,x_2=.05,x_3=.09\) as exact rationals and
\(x_6=t\). Let
\(F=\mu(X)\prod_{i=1,2,3,6}(X-x_i)\), a monic ten-site
hull. Solve for the remaining monic quadratic factor by
\(\int F(X)(X^2-sX+p)=\int XF(X)(X^2-sX+p)=0\).
The two-by-two pivot is strictly live. Both roots are
real and separated; \(x_4\in(.1358,.1360)\),
\(x_5\in(.2355,.2358)\). The six earlier proper
labels are in strictly increasing numerical order
and below every quartic orientation for the last
proper clock.

The endpoints, quartic roots, and six earlier proper
sites are twelve distinct scalar labels. All exact
cardinal weights are nonzero, with a live denominator
and strict enclosure for each. At these weights any
polynomial of degree at most thirteen is integrated
exactly by division by the full monic degree-twelve
hull and its two moment identities. If wanted, the
numerical origin mass can be split into two nonzero
physical masses without changing this scalar rule;
this observation does not assert existence of either
physical row. There are four candidate choices of
\(z\) among the quartic roots; the other three
quartic roots then join \(0,1\) as the intended
old measured sites. Their old causal realization
and the final compatible reverse self are separate
requirements.

## Replay

The verifier is standalone exact rational algebra,
with python-flint Arb for the real contraction, root
brackets and signs. It does not import any physical
tableau or use floating-point roots as certificates.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
