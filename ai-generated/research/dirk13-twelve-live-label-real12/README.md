# Actual 17-stage real DIRK of exact order 12 with 12 distinct nonzero-weight labels

This is the eight-old-plus-nine-new Hermite architecture with all three
old copy outputs (not just the origin) live. Both formerly unpayable
size-13 scalar tests J4·x⁴B and H1·x⁴B now vanish. The new rule is
defined exactly by five rational early reverse sites and the simple
real roots of a single rational quintic, not a floating-point table.
It is an intermediate construction, **not** a smaller upper bound
for ordinary real DIRK13.

## Exact physical tableau

Run `live12.py` to generate the exact data in `live12-roots.json`.
In the reflected coordinate Y=L(1−x), the step length is L=20. The
reverse prefix begins at 0 followed by five proper nodes

    Y_i = 1, −4/5, 1/3, 1/12, −37628/9585.
    g_i = 1/6, −2/15, 5/1314, 25/43776, −1757869386579222782/882216663872133015.

Here g is the *normalized* reverse cubic error, with g_0=0.
The degree-five T in the JSON has five simple roots in (0,1);
`live12.py` proves this by exact Sturm counts and isolates all roots.
In increasing order call them z1,...,z5. Append L z1,L z2,L z3 as
the final three proper **reverse** sites (eight proper in total).
The old forward copies are at 0, a=1−z4, b=1−z5. In forward order
the new rows are precisely the nine reflected reverse sites in reverse
list order, so the true terminal clock is 1. Together the three old
sites and nine new sites are 12 distinct labels.

Use the exact symbolic eight-row old bank of
[`dirk13-two-free-copy-eight-bank`](../dirk13-two-free-copy-eight-bank/README.md)
at ratio b/a and scale a. All its denominators and the copy-rank
gates are away from zero at this ratio (see its sharp domain).
The output weights are the twelve cardinal quadrature weights on
these exact labels; all other old output weights are zero. In
particular the three actual old weights, in chronological slots
0,5,7, are near 0.0209070261, 0.195158805, and 0.122541711.
Every one of the twelve live weights is certified nonzero.

## Why the real quintic attaches to the rational prefix

Write S(Y)=product_(i=1)^5(Y−Y_i) and
lambda_i=Y_i/[g_i S'(Y_i)]. Find a polynomial T of degree ≤5 such
that, up to one common nonzero scalar,

    integral_0^1 X(1−X) T(X) q(L X) dX = sum_i lambda_i q(Y_i),   deg(q)≤5.

The positive weighted moment matrix is invertible. Expanding in the
Jacobi polynomials P_k^(1,1)(2X−1) gives the rational coefficients in
`live12.py`; their squared norm is (k+1)/[(2k+3)(k+2)]. The displayed
T is this nonzero polynomial up to overall scaling. For q=S the right
side vanishes; hence the integral of the full degree-12 nodal hull
Omega(Y)=Y(Y−L)S(Y)T(Y/L) vanishes. Nodal division proves the twelve
cardinal weights exact through degree 12. For q=S/(Y−Y_i), the right
side is Y_i/g_i. Thus I[Omega/(Y−Y_i)] is proportional to Y_i/g_i,
which is exactly the required weighted cubic value at these five
early reverse sites.

More generally, on all eight proper sites G/w equals g times one
overall fixed clock-normalization factor, where
g_i=Y_i H_1/(6 H_i) and H_i is the integral of the nodal hull
divided by its i-th node factor. The node-derivative identity gives
G_i B_i Dproper'(x_i)=constant ≠0, with B=x(x−a)(x−b);
G_terminal=0. Therefore G annihilates B P6 as before. The old
weights do not spoil these identities, since B=0 at the three old
outputs. For a general seven-proper-site prefix, the identical
argument gives a cubic density multiplying Y(L−Y) through degree
seven. Its existence is equivalent to the four Jacobi moments
of lambda at k=4,5,6,7 vanishing; the three real roots must supply
the eighth proper site and the two non-origin old copies.

## Causal seven-adjoint stencil and rooted equality

In the Y-normalization put W_k=w Y^k. The reverse operator
Ahat=L diag(1/w) N^T diag(w) is constructed on the chronological
reverse sites. It obeys

    Ahat 1=Y,        Ahat Y=Y²/2,     Ahat Y²=Y³/3+g,
    Ahat Y³=Y⁴/4+g P1,   Ahat g=g Q1,
    Ahat Y⁴=Y⁵/5+g P2,   Ahat(Yg)=g Q2,

with Pj,Qj polynomials of degree ≤j. At the first j+1 sites, the
physical reverse taps are determined by a Vandermonde solve on
monomials up to degree j for j=1,...,5. The polynomials Pj,Qj are
the interpolants of the normalized error through the earliest j+1
proper sites. At j=5 additionally enforce the prescribed Y⁵ read.
`symbolic.py` checks all determined reads by *exact rational*
arithmetic; it does not clear a potentially vanishing g-pivot.
At j≥6 use the first seven sites as taps with the above seven basis
functions, whose seven-by-seven matrix is certified nonsingular.

Convert back to the physical N, and put exactly
(F−N sigma)/sigma_8 in column 8 of the **reverse-indexed** matrix
(the first column in actual forward order), with F=B², sigma=F'.
The correction preserves all seven adjoints: its output kills
W0,...,W4,G,YG by exact scalar integration by parts and the
annihilation of B P6. Sigma and F vanish at both weighted old ports
and the origin. Fold the exact physical matrix by

    (A z)_new = evaluation[J D z_old] + N(z_new−evaluation[D z_old]).

The old origin and old copies both evaluate and integrate the decoder
exactly, making the full weighted integration-by-parts transfer
unchanged when their nonzero weights are included. The seven adjoints
imply J3,H0 in G P1 and J4,H1 in G P2, while all true new and
old-copy profiles through size seven are pure by N sigma=F.
The whole rooted equality induction is given in the order-12 packet
[`dirk13-eight-plus-nine-real12`](../dirk13-eight-plus-nine-real12/README.md).
Here J4,H1 already annihilate B P4, strictly stronger than that proof
requires. All 7,813 rooted conditions through size twelve therefore
hold **as exact algebraic equalities**, independent of intervals
containing zero. The literal A is ordinary lower triangular, with first
diagonal zero and second a/8 nonzero.

## Definite failure and scope

All full-order-13 reverse conditions would additionally require
Ahat(Y²g)=g Q3 for a cubic Q3 fixed by the first four proper sites.
The fifth proper row instead has exact rational normalized-coordinate
residual −55141982184645196439569384526518/2330627481496996847918160823125.
Every sixth Y-power read through degree five on those six sites
was fixed by its nonsingular monomial Vandermonde. Thus changing
later rows cannot fix this reverse prefix.

Independently, `actual12labels.py` constructs strict real enclosing
intervals for every coefficient of the 17-row tableau and replays
all 20,299 rooted trees. At grade 13 there are 4,560 definitely
nonzero residuals out of 12,486, with first
91 b·[c⁵ A(c⁶)]−1 near +0.000043002059971055. This strictly signed
residual proves *exact* order twelve. Zero-containing top intervals
are not promoted to exact successes. The real order-13 minimum
interval remains 17–18.

Reproduce with SymPy and python-flint in the sibling packet layout:

    python -B live12.py
    python -B actual12labels.py
