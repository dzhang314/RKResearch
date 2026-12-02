# Division-free cofactor moments for the moved fifth-delayed fold

The actual separated-prefix scalar equations admit a
Newton-basis cofactor calculation that does not divide by
any proper clock difference or height. The eighth height
quadratic also admits a direct calculation without the
seven/eight coordinate solves. These are exact reductions
of the original separated physical formulas, not new
weighted order claims. The original physical feature
pivots and distinctness must still be paid at any
proposed separated solution. Confluent polynomial
values themselves do not represent physical rows.

## The true returning height, directly from its original mark

Use the four-proper history and fifth-contact notation
from the [earlier literal proof](../dirk14-null-restore-fifth-delay-other-fifth/README.md).
On either regular fifth root $w$ of the unsquared contact,
put $e=a_0/V(w)$, $p_5=p+eM$ and $R_1=M(Y-w)$.
The earlier three primitive identities prove that $e$ is
the actual height correction and the seventh self is
exactly zero. Thus $p_5$ agrees with the actual height at
zero and the five proper labels before the last return,
and need not agree at the exceptional first $1$.
For an unknown returning height $H$, put
\[
 p_{6,H}=p_5+\frac{H/2-p_5(1)}{R_1(1)}R_1 .
\]
The denominator here is distinctness from the exceptional
$1$, not distinctness between $v$ and $w$. The two physical
$1$ rows have heights $0,H$ and opposite $g$ of magnitudes
$1/6$. Therefore on **all eight original coordinates**
the height inputs are exactly $p_{6,H}-3H g$.

For $q\in P_5$, the original scalar output at the
returning row is
\[
 \ell_H(q)=Jq(1)+g_2 S(q)+H\mathcal T q(1),
 \qquad
 S(q)=6\bigl((q(0)+q(1))/2-Jq(1)\bigr),\quad g_2=-1/6.
\]
The actual $(Y-1)h$ samples are those of $q_6=(Y-1)p_5$,
including both $1$ entries. Let $b=[Y^6]q_6=e\ne0$ and
$q_l=q_6-bY^6$. The two original marked equations require
\[
 b\,\ell_H(Y^6)=H(R-Q)(1)-\ell_H(q_l).
\]
This extends the original scalar functional to $P_6$.
The original $Ag=g_2/2+H$ now gives the one remaining
true second-mark equation
\[
 \ell_H(p_{6,H})-3H(g_2/2+H)-H Q(1)=0.
\]
It is precisely the original quadratic: on separated
coordinates the original row is the unique functional
on $P_6+g$, and both expressions compute its $Ah-HQ(1)$.
This proof does not replace the two $1$ rows by one.
Use the usual strict leading and discriminant guards.

## A division-free discrete cofactor

Let $Y_0,\ldots,Y_{n-1}$ be the actual proper numerical
labels, here $n=6$, and $h_i$ their signed pooled heights.
Set $E=\prod_i(Y-Y_i)$ and $q=p_{6,H}/Y$. The last division
is exact at the origin, and $h_i=Y_iq(Y_i)$, using the
height $H/2$ at the exceptional numerical $1$. Let $T_q$
be multiplication by $q$ on $\mathbb R[Y]/E$ and put
$A_q=\operatorname{adj}(T_q)(1)$. For separated labels
the evaluation basis diagonalizes $T_q$. Thus the value
of $A_q$ at $Y_i$ is $\prod_{k\ne i}q(Y_k)$, even when
some of these values vanish (by the adjugate identity,
or the diagonal basis directly). Leading cardinal
interpolation now gives, for every $j\ge0$,
\[
 \eta^j\sum_i \frac{Y_i^{j+1}\prod_{k\ne i}h_k}{E'(Y_i)}
  =\eta^j\left(\prod_iY_i\right)
      [Y^{n-1}]\bigl(Y^j A_q\bmod E\bigr).
\]
In particular these are exactly the seven height-cleared
sums used in the original signed cubic solve, with the
same amplitude and scalar equations, not a new quadrature
condition.

For the right side use the Newton polynomials
$N_i=\prod_{k<i}(Y-Y_k)$. The multiplication matrix in
this basis is lower triangular with $d_i=q(Y_i)$ on
the diagonal: reduce $q$ successively on the suffix
$Y_j,\ldots,Y_{n-1}$ to obtain column $j$. Each step is
the monic synthetic division of $q-q(Y_i)$ by $Y-Y_i$;
no knot difference is inverted. If $T_{ij}$ are the
entries, set $a_0=1$ and
\[
 a_i=-\sum_{j<i}T_{ij}a_j\prod_{j<k<i}d_k .
\]
Solving the triangular system $T_q x=1$ when $d_i$ are
live shows that $a_i=x_i\prod_{k\le i}d_k$.
Consequently the Newton coefficients of $A_q$ are
$a_i\prod_{k>i}d_k$. The latter formula is polynomial in
the matrix entries and holds at singular diagonals also
(for example by applying the live formula on $T+tI$).
Finally multiply by $Y$ using
$Y N_i\equiv Y_i N_i+N_{i+1}$ with $N_n=0$ modulo $E$.
The top coefficient is the last Newton coordinate.
This construction applies unchanged at repeated numerical
knots, including a singular multiplication matrix; it
does not require interpreting any old cardinal term at
such a knot.

## Exact and outward replays

The rational replay computes independent monomial
multiplication matrices, adjugates and every tested
top coefficient, at simple, double and triple knot
patterns, including singular $q$. With the fixed
opposite old data and the rational moving head from
the two-root proof, the outward replay compares the
division-free circuits with the original literal
separated eight-row routines for all eight radical
choices, including negative seventh clock choices.
It checks actual numerical separation and nonzero
heights, repeats all 72 original reads per branch,
and compares scalar moment residuals, the amplitude,
cubic coefficients, original heights and their first
derivatives. These arithmetic comparisons supplement
the exact identities above rather than inferring them
from intervals containing zero.

The cofactor calculation removes the scalar divided
differences as a source of apparent blowup. It does
not remove a genuine vanishing height/radical or
singular earlier feature system, solve the scalar
moment equations, or certify an ordinary ninth.
All actual stage and quadrature guards must be checked
at a separately certified real zero.

SymPy and python-flint. The direct same-branch sources
are pinned by their manifest.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python3 -B replay.py | diff -u expected.txt -
