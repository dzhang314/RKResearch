# An explicit finite spectrum for the visible active-pair origin branch

**Scoped theorem.** Take a real ordinary lower triangular twenty-stage
Runge–Kutta method of order fourteen with original ranks
\[
 (e_6,\ldots,e_{12})=(12,14,15,16,18,19,20),\qquad
                    \dim U=0,\quad f_5=4 .
\]
Grade is rooted size minus one, \(M_j=\operatorname{Ann}E_{13-j}\),
and \(U\) is the maximal clock-invariant part of \(M_4\).
Use the strict-support cyclic case with a two-raw actual affine
pole, as in the
[visible-cubic restriction](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-active-pair-visible-cubic-origin-restriction/README.md).
Assume the true cubic \(g\) has nonzero scalar trace \(P\) on
the physical cyclic support. Then the five actual exterior
weights include the literal weighted origin, and their real
non-Gauss parameter \(\lambda\) is nonzero and is a root of an
explicit nonzero polynomial of degree at most \(3360\),
defined below without expansion. This is a finite parameter
restriction, not a proof that any of its roots are feasible
or impossible.

## 1. The clean hull and the scalar cubic

Write \(L_j\) for the shifted Legendre polynomials with
\(L_j(1)=1\), and set
\[
 H=(L_6+L_7)/x,\qquad Q_\lambda=H-\lambda L_7 .
\]
The five weighted exterior axes are true \(E_7\) axes,
and \(F_7\) vanishes at each of them by the original
weighted pairing and unit clock exit. Their actual
clocks are distinct; one is the literal first zero.
Write \(a,b,u,t\) for the four nonzero clean clocks
in forward chronological order. With \(K_6\) the
ordinary integral reproducing kernel on \(\mathcal P_6\),
the scalar model of the actual clean origin axis is
\[
                    b_0 K_6(x,0)+\gamma L_7(x).
\]
Indeed pairing the axis with ordinary powers through
degree six fixes that part of its true \(E_7\) scalar
model, leaving only the \(L_7\) coefficient. Its model
vanishes at each other weighted clean. At a Gauss
root \(s\) the kernel \(K_6(x,s)\) is proportional
to \(L_7(x)/(x-s)\), nonzero at zero. Hence no proper
clean is a Gauss root, since otherwise that origin
model could not vanish there. Christoffel–Darboux gives
\(K_6(x,0)=(7/2)H(x)\), so the exact parameter
\(\lambda=-2\gamma/(7b_0)\) is well-defined and
\(Q_\lambda\) vanishes at \(a,b,u,t\). Neither \(b_0>0\)
nor a range on these clocks is assumed.

Let \(S=x(x-a)(x-b)(x-u)(x-t)\).
The actual visible-cubic identity (1) of the parent,
tested against \(S\mathcal P_5\) through degree ten,
gives \(SP\perp\mathcal P_5\). Its degree is at most
eight, so \(SP\) lies in
\(\operatorname{span}(L_6,L_7,L_8)
=\operatorname{span}(L_6,L_7,x L_7)\) by the Legendre
recurrence. At any proper clean,
\(L_6/L_7=\lambda x-1\) and \(L_7\ne0\).
Thus vanishing at two distinct proper cleans
forces \(SP\) to be proportional to
\(L_6+(1-\lambda x)L_7=xQ_\lambda\).
Indeed if \(SP=A L_6+(B+Cx)L_7\), the two reads
give \(B=A,\ C=-\lambda A\); \(A=0\) would make
\(P=0\). Canceling \(x\) gives the exact nonzero
complementary polynomial
\[
                 P\ \propto\
               \frac{Q_\lambda}{(x-a)(x-b)(x-u)(x-t)} .
\tag{1}
\]

## 2. The actual first two clean reads fix the monic cubic

For any polynomial \(D\) of degree at most three,
\(D(C)(P(c)-g)\) is a genuine input of grade at
most six with scalar model \(DP\), and is supported
only on the five weighted cleans. This is the
protected grade-three cubic input of the parent;
its true forward primitive error is in \(F_7\)
and zero at every weighted clean. For
\(D=x(x-a)\) and \(D=x^2(x-a)\) the input
vanishes through the physical first nonzero
clean at \(a\), including the literal origin
and the own read. For \(D=x(x-a)(x-b)\)
it vanishes through the second at \(b\).
Thus all three corresponding scalar primitive
reads at those rows vanish by triangularity.

With \(J\) the primitive from zero, put \(F=J^3[xP]\).
The first two reads say \(F(a)=F'(a)=0\):
use \(J[(x-a)R](a)=-J^2R(a)\) and
\(J^2[xR]=xJ^2R-2J^3R\).
The third says \((b-a)F'(b)-2F(b)=0\).
Since \(a,b\) are nonzero and distinct and
\(F\) has a root of order at least four at zero,
its degree at most seven gives
\(F=x^4(x-a)^2(Ax+B)\).
Substitution at \(b\) gives
\(5A b+4B=0\). If \(A=0\) then also \(B=0\) and
\(P=0\), impossible. Taking \(F'''/x\) proves
that \(P\) really has degree three and its monic
normalization is
\[
 p_{a,b}(x)
   =x^3-\frac{8a+5b}{7}x^2+
         \frac{2a^2+5ab}{7}x-\frac{a^2 b}{7}.
\tag{2}
\]
Then \(\lambda\ne0\), since \(SP\) has degree eight
and \(xH\) only degree seven.

## 3. Exact unexpanded polynomial and degree

Over the rational function field in \(\lambda\),
take all seven roots of \(Q_\lambda\). Let \(a,b\)
be an ordered pair of different roots, and let
\(\{u,t\}\) be an unordered pair of different roots
from the other five. This gives exactly
\(7\cdot6\cdot\binom52=420\) roles. The two later
clean labels enter (1) only through their unordered
pair; both physical orderings are therefore covered.
Write \(a_7=-\lambda\operatorname{lc}(L_7)\)
for the actual leading coefficient of \(Q_\lambda\)
and set
\[
 \begin{split}
  Z_{\mathcal R}(x)&=
        Q_\lambda(x)/[(x-a)(x-b)(x-u)(x-t)],\\
  \delta_{\mathcal R,j}
       &=[x^j](Z_{\mathcal R}-a_7 p_{a,b}),\quad j=0,1,2,\\
  N(\lambda)&=\prod_{\mathcal R}
                \left(\sum_{j=0}^2\delta_{\mathcal R,j}^2\right),
        \qquad \mathcal N(\lambda)=\lambda^{2520}N(\lambda).
 \end{split}
\]
The quotient is exact on the role roots, and can
equally be defined by formal long division by the
monic four-factor divisor; no role denominator is
introduced. The leading coefficient cancels against
\(a_7p_{a,b}\). The true \(P\) role has each
\(\delta_{\mathcal R,j}=0\) by (1)–(2). The symmetric
product specializes at every \(\lambda\ne0\) by Vieta,
using all seven roots with multiplicities even in a
hypothetical singular fiber.

The product is symmetric in the seven roots, so
\(N\) is rational over \(\mathbb Q\). Each coefficient
\(\delta_{\mathcal R,j}\) is at most affine in
\(\lambda\) and has total root degree at most \(3-j\)
by monic division and (2). Each sum of squares has
\(\lambda\)-degree at most two and root degree at
most six before substitution. The product has
\(\lambda\)-degree at most \(840\) and root degree
at most \(2520\). In its expression in elementary
symmetric polynomials the root-weighted degree
remains at most \(2520\) (the \(i\)-th elementary
polynomial has weight \(i\)); the coefficients still
have \(\lambda\)-degree at most \(840\).
Each elementary value after substitution is an
affine polynomial in \(\lambda\) divided by
\(-\lambda\operatorname{lc}(L_7)\), with the appropriate
Vieta sign. Thus the displayed \(\lambda^{2520}\)
clears all parameter denominators; the nonzero
leading scalar only changes rational constants.
For a monomial with \(j\le2520\) elementary factors,
the substituted numerator has degree at most \(j\)
and is multiplied by \(\lambda^{2520-j}\).
Consequently \(\mathcal N\in\mathbb Q[\lambda]\)
and \(\deg\mathcal N\le840+2520=3360\).
No degree attainment is asserted.

## 4. Nonzero over the real degeneration, not a complex sum-of-squares assertion

The six roots of \(H\) are real and simple: at
successive Gauss roots of \(L_7\), \(H=L_6/x\)
alternates sign by interlacing of the adjacent
Legendre polynomials, and \(H\) has degree six.
For sufficiently small nonzero real \(\lambda\)
each of these six roots has a distinct finite
real lift. The remaining seventh root is real
by real coefficients and uniqueness, and goes to
infinity. Vieta gives that \(\lambda\) times this
far root has a nonzero real limit,
\(\operatorname{lc}(H)/\operatorname{lc}(L_7)\).
Thus all 420 factors can be checked for nonzero
on the same small real degeneration:

* If the far root is not selected in the four
  role labels, the unnormalized quotient
  \(Z_{\mathcal R}\) tends by monic division to
  the nonzero quadratic \(H\) divided by the
  four selected finite factors. The comparison
  \(a_7p_{a,b}\) tends to zero.
* If the far root is \(a\) or \(b\), the quotient
  is \(a_7\) times a monic polynomial with three
  bounded roots and tends to zero. But the
  \(x^2\) coefficient of \(a_7p_{a,b}\) has a
  nonzero limit: exactly one of \(a,b\) is
  unbounded and the corresponding \(\lambda a\)
  or \(\lambda b\) limit is nonzero.
* If the far root is one of the later two
  selected roots, write \(d\) for the other
  later, finite one. After dividing by \(a_7\),
  the quotient tends to a nonzero multiple of
  \(H/[(x-a)(x-b)(x-d)]\), with all three finite
  labels now distinct roots of \(H\). If its
  monic limit were \(p_{a,b}\), then the identity
  \(J^3[xp_{a,b}]=x^4(x-a)^2(x-5b/4)/210\)
  would force its first primitive of §2 to vanish, giving
  \[
            J\!\left[\frac{xH(x)}{(x-b)(x-d)}\right](a)=0 .
  \]
  This is forbidden by the
  [verified fixed 60-role H gate, §2](../dirk14-width-twenty-deficient-twelfth-low-nonplateau-complete/README.md#2-fixed-gauss-and-three-later-gates)
  on its six simple roots. Only that exact
  polynomial certificate is reused; none of
  its tableau rank or clean allocation premises
  is inferred here.

Thus on a sufficiently small nonzero real
interval each sum of squares is positive.
This proves \(N\), and hence \(\mathcal N\),
nonzero as algebraic expressions even though
a complex specialization of one sum could
have cancellation. The proof gives no
description, computation, or exclusion of
the roots of \(\mathcal N\).

This is a source-only finite parameter
restriction, not the exclusion of the
visible literal-origin allocation. It adds
no numerical or Lean run.
