# Eight stages give strict SDIRK linear order seven

Over the reals the strict SDIRK minimum at order seven is **eight
stages for time-dependent linear systems**, but
[nine for quadratic tests or ordinary order](../SDIRK7-QUADRATIC-TEST-BOUND.md).
The new real tableau has a positive common diagonal and eight
strictly increasing abscissae in $(0,1)$.

The lower bound of eight already follows from the linear word
conditions. The [split eight-column argument](../SDIRK7-QUADRATIC-TEST-BOUND.md#eight-columns-recover-one-cubic-condition)
uses only words to prove independence of those columns; its
quadratic tests are needed only for the later recovery of the
cubic condition. For the upper bound, the [exact replay](verify.py)
checks the following tableau.

## The algebraic construction

Use the normalized matrix $B=zA$. Write $J$ for formal integration
from zero, $I_z(X^j)\coloneqq z^j/(j+1)$ for the normalized
polynomial moment, and $P^*(X)\coloneqq P(z-X)$ for reflection.
For a scalar parameter $u$, define
$$
 H(X)\coloneqq u^2(u-1)-u(u-2)(2u-1)X
       +\tfrac12(u-2)(u-1)^2X^2,\qquad F\coloneqq JH-H .
 \tag{1}
$$
The two causal equations are calculated using
$$
 \begin{aligned}
 T&\coloneqq I_z(HF^*), & L&\coloneqq I_z(XHF^*),\\
 M&\coloneqq I_z(XFH^*), & S_j&\coloneqq I_z(X^jHH^*).
 \end{aligned}
 \tag{2}
$$
Let $Q$ be the primitive integer polynomial of $I_z(FF^*)$,
and $P$ that of $(S_2T^2-(L+M)S_1T+LMS_0)/z^2$.
They come from the [two-ended causal calculation](../strict-sdirk7-eight-stage-face/README.md#3-four-causal-cancellations)
with the same spacing at the two ends. Define $W(u)$ as the
monic quotient of $\operatorname{Res}_z(Q,P)$ by
$u^{68}(u-1)^{48}(u-2)^{28}$. It has degree 48. The replay checks
opposite signs at $3288/1000$ and $3289/1000$.
In the rational quotient by $W$, set $z$ to the root of the
degree-one subresultant of $P,Q$. The script checks its
denominator and $z$ are units, and verifies $Q=P=0$ by
direct substitution. Evaluation at the real root is therefore
well-defined for the construction.

Set the normalized middle abscissa to $a=L/T$. The normalized
stage clocks and output weights are
$$
 \begin{aligned}
 (x_1,\ldots,x_8)&\coloneqq
   (1,1+u,1+2u,a,z-a,z-1-2u,z-1-u,z-1),\\
 D(X)&\coloneqq \prod_{i=1}^8(X-x_i),\qquad
 W_i\coloneqq I_z\bigl(D(X)/(X-x_i)\bigr),\qquad
 b_i\coloneqq W_i/D'(x_i).
 \end{aligned}
 \tag{3}
$$
The replay reconstructs the strict-lower taps of $B-I$ from
the first three chronological columns by interpolation, one
fourth-coordinate equation, and reflection of the rear taps
using the output weights. It verifies all inverted quantities
by multiplication in the quotient. The actual tableau is
$A=B/z$, with weights $\mathbf b$, and has clocks $x_i/z$.
The causal equations are only used to construct a candidate;
the verification below does not assume that they imply order.

## Direct verification of the tableau

Starting from $\mathbf1$, the verifier applies $B$ and
$\operatorname{diag}(x_1,\ldots,x_8)$ in every binary word
of length at most six. For length $m$, its tested normalized
weight is $z^m/((m+1)\prod_i i)$, where the product runs over
positions of the primitive operator $B$, starting at the input.
Dividing by $z^m$ gives the exact ordinary weight for the word.
These are 127 evaluations, representing 64 distinct trees
through order seven.

The order-eight tall residual is a unit, so linear word order
is **exactly seven**. The order-five quadratic fork
$[[\bullet]]\mathbin{\#}[[\bullet]]$ has elementary-weight
residual against $1/20$ in the verified rational interval
$$
 (14081698085,\;14081698086)/10^{15}.
$$
The code also verifies its inverse in the quotient. Since all
trees through order four are words, ordinary order is exactly
four. For arbitrary smooth time-dependent affine equations,
augmenting by $t'=1$ gives only word conditions: all nonleaf
subtrees have zero time component, so a derivative evaluated
in two or more of those state directions vanishes. Conversely,
the [triangular test systems](../DIRK-LINEAR-WORD-BOUND.md#which-odes-detect-the-conditions)
isolate each word condition.

An independent check enumerated all 85 rooted trees through
order seven directly on the rescaled tableau. All 64 word trees
passed; all 21 other trees failed in the exact algebra.

Run `python3 verify.py` with SymPy and python-flint and without
optimization (the checks use assertions). This is an
exact-arithmetic certificate, not yet a Lean theorem.
