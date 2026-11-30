# The nonzero fourth rational residue fails at the actual ERK12 terminal bank

**Result.** At strict real width nineteen with ordinary
rooted order twelve, take \(f_5=5,f_6=6,r=2,f_4=4\)
and the many-label rational one-escape adjoint
\[
  W=\operatorname{Ann}(E_6)=\sigma P_5,\quad
  \ell=bA-b(I-C)=(C-\eta I)\sigma,\quad
  \sigma\in L_4\setminus L_3 .
\]
If the true head fit off the pole is
\(h_i=P(c_i)/(c_i-\eta)\) with \(P(\eta)\ne0\),
then no such tableau exists. This resolves the
remaining literal-origin branch of the
[fourth rational reduction](../erk12-nineteen-minimal-sixth-r2-one-escape-fourth-rational/README.md#2-a-nonzero-rational-residue-gives-exactly-two-quiet-axes).
The actual zero-residue, gauge-resistant pole
and the localized accessory with three or four
support members are separate. The real interval
remains **19–21**.

## 1. Physical suffix and genuinely paid reverse bank

Use grade equal to size minus one, \(Y=I-C\),
and \(\rho=1-\eta\), so \(\ell=\sigma(\rho-Y)\).
The preceding reduction gives fourteen actual
active sites for \(\sigma\) and \(\ell\), all at
different clocks and all off the pole. It gives
three literal raw core axes spanning \(U\), and
two further quiet axes: original physical origin
and one living nonorigin quiet stage \(j\). They
are \(U,h\)-silent. Stage \(j\) has at least six
later active sites, so \(j\le13\).

No raw core axis can occur after two distinct
nonzero genuine \(h\)-reads. In fact its true
\(A\)-advance, grade five, is in \(U+hP_1\);
strictness zeros the affine head coefficient at
both these earlier clocks. Its outgoing taps
are then only to even later raw core axes,
which also follow the same two heads. The span
of all such late raw axes is a coordinate ideal,
\(A\)-invariant and killed by the original \(b\).
Deleting that ideal transports the constant,
products, \(A\) and every elementary weight to
a strict tableau of smaller width, impossible
by the real eighteen-stage exclusion. A raw
stage at physical 13 or later would already
have at least eight preceding active sites
(at most two other raw and two quiet axes
among the first twelve); at most five have
\(h=0\) by the nonzero numerator of degree at
most five. Thus every raw axis is before 13.
Consequently the six actual terminal positions
14–19 are active, distinct, off the pole,
and physically consecutive.

Write \(y_i=1-c_{13+i}\) for \(0\le i\le6\).
Let \(v_1\) be the normalized \(\sigma\)-barycentric
column on actual positions 14–19, and \(w_1\)
the corresponding \(\ell\)-barycentric column:
\[
 (v_1)_{13+i}=\frac{1}{\sigma_{13+i}\prod_{k\ne i}(y_i-y_k)},
 \qquad v_1=(\rho-Y)w_1 .
\]
Here \(i,k\in\{1,\ldots,6\}\). Define
\(w_{k+1}=(Y-y_k I)w_k\) for \(1\le k<6\).
Then \(w_k\) is the corresponding \(\ell\)-
barycentric column on the final \(7-k\) sites:
it kills the \(\ell\) marks of degree below
\(6-k\), with the degree \(6-k\) mark equal to one.

Define \(v_0\) as the \(\sigma\)-barycentric
column on the final seven sites if physical 13
is active, and \(e_{13}\) otherwise. It is true
\(E_6=\ker(\sigma P_5)\), and
\(A v_0=k_0 v_1\) by the strict support and
the exact \(E_7=\ker(\sigma P_4)\).
The early backward ranks are
\(L_i=\ell P_{i-1}\) for \(1\le i\le3\):
\(L_3\) lies in \(\sigma P_3\) by its two
genuine clock marks and the degree bound of \(W\),
and any extra direction over \(\ell P_2\)
would put \(\sigma\) in \(L_3\). Lower marks
then give \(L_2\). Thus
\[
 \begin{split}
 Av_1 &= U_2(Y)w_1,& \deg U_2&\le2,\quad U_2(y_1)=0,\\
 Aw_2 &= V_2(Y)w_2,& \deg V_2&\le2,\quad V_2(y_2)=0,\\
 Aw_k &= k_k w_{k+1}&&(k=3,4,5).
 \end{split}
\]
For \(Av_1\) use its true \(E_8\) and the
three \(\ell P_2\) marks on its last five
possible sites. For \(Aw_2,Aw_3\) use the
two \(L_2\) marks whose genuine advances
lie in \(L_3\); the last possible supports
are four and three respectively. For
\(Aw_4\) use \(\ell A\in L_2\) and last
two sites. The last \(Aw_5\) is literal
strictness. These bounds are polynomial
statements on exact physical supports.

The published
[two lowest reverse pivots](../erk12-nineteen-minimal-sixth-cyclic-r2-quintic-minimum/README.md#1-two-exact-reverse-pivots-paid-at-grades-two-and-three)
apply to the first three actual distinct
active reverse sites, using only \(L_2,L_3\).
Thus the leading coefficients of
\((\ell A)/\ell\) and \(((\ell Y)A)/\ell\)
have degrees one and two, giving \(k_5,k_4\ne0\).
Then the exact \(bA^2Yw_3=3bA^3w_3\) forces
\(k_3\ne0\) as well: otherwise the left side is
\(bA^2w_4=k_4k_5 b w_6\ne0\), since the true
terminal \(b_{19}\ne0\).
The ordinary primitive
\(bY^n A z=bY^{n+1}z/(n+1)\) is genuine for
\(z=v_0,v_1,w_2,w_3\) through
\(n=4,3,2,2\) respectively. This follows from
the actual residual \(\ell_{n+1}\in L_{n+1}\)
and the indicated \(W,L_4,\ell P_2\) marks.
In particular \(w_3\)'s last test uses its
three exact barycentric marks, not a degree
promotion of the numerical vector.

## 2. Two exact terminal vetoes in sigma normalization

Normalize only the six terminal reads by
\(\beta_i=b_{13+i}/\sigma_{13+i}\).
No living assumption is needed there except
at terminal. Neither \(\beta\) can agree with a
cubic on these six points nor \(\beta_i y_i\)
with an affine polynomial.

For the cubic possibility with polynomial \(Q\),
the genuine \(\sigma YQ(Y)\in L_4=\sigma P_4\)
advances into \(\sigma P_5\). On the first six
reverse rows its advance equals \(bY A\) by
strictness and the hypothesized equality on all
predecessors. The genuine formula
\(bY A=bY^2/2+\ell R_1(Y)\) has
\(\deg R_1\le1\). On the measured six points
the advancing polynomial is therefore
\(Y^2Q/2+(\rho-Y)R_1\), of degree at most five,
hence that identity holds globally after
multiplying by \(\sigma\).
Subtracting yields \(H A=HY/2\) for
\(H=Y(b-\sigma Q)\), with clock products
understood componentwise. In reversed
strict order its first nonzero read would
have nonzero clock and so is impossible.
But \(H1=1/2\) by the actual ordinary and
\(\sigma\) moments.

For the affine possibility \(\beta_i y_i=L(y_i)\),
put \(H=bY-\sigma L(Y)\).
The two genuine advances of
\(\sigma L(Y),\sigma Y L(Y)\) from \(L_4\)
lie in \(\sigma P_5\). Compare on the six
measured rows with the true \(bY A,bY^2 A\),
using
\(bY^2 A=bY^3/3+\ell R_2(Y)\), \(\deg R_2\le2\).
The resulting degree-at-most-five identities
give \(H A=HY/2\) and
\((HY)A=HY^2/3\) globally. Now \(HY\) itself
is zero at unit reflected clock zero.
Strictness implies \(HY=0\), contrary to
\(HY1=bY^21-\sigma YL(Y)1=1/3\).
No reversibility of the ordinary tableau is used.

Set
\(B_n=bY^n v_1,\ D_n=bY^n w_1\).
The two vetoes imply respectively
\[
       (B_0,B_1)\ne(0,0),\qquad
       (B_1,B_2,B_3,B_4)\ne(0,0,0,0).
\]
For example, consecutive barycentric moments
remove leading coefficients successively:
the first two are the top moments of \(\beta\),
and the last four those of \(Y\beta\), on six
distinct sites.

Also \(k_0\ne0\). If physical 13 is active and
\(Av_0=0\), the exact ordinary comparisons
\(bA^n v_0=bY^n v_0/n!,\ 1\le n\le5\) give five
zero barycentric moments for \(Yb/\sigma\) on
seven sites. Its interpolant is affine, hence
is affine on the six terminal sites, forbidden.
These word comparisons use only the genuine
positive-cost residual recurrence and the
true \(v_0\in E_6\).
If physical 13 is quiet, \(b_{13}\ne0\).
The reflected clock \(a=y_0\) cannot be zero:
the unit \(e_{13}\in E_6\) would trigger the
[actual delayed marker](../erk12-nineteen-minimal-sixth-invariant-adjoint/README.md#1-broad-ingress-noninvariance-and-the-true-forward-marker).
Indeed its eight earlier distinct active sites
supply eight genuine reveals; here even a
possible clock-zero active site gives an
independent head read, since \(P(0)\ne0\)
by the literal origin mismatch, and such an
active site is off \(\eta\). All eight have
zero \(U\)-read. Nonzero \(a\) then gives
\(bA e_{13}=b_{13}a\ne0\).

## 3. The active physical-13 possibilities are all impossible

Write \(a=y_0\), and
\(U_2(X)=\omega+(X-\rho)(\alpha+\gamma X)\).
The genuine primitives and the actual transition
\(v_1=(\rho-Y)w_1\) give
\[
 B_n=\rho D_n-D_{n+1},\qquad
 \omega D_n=\alpha B_n+(\gamma+1/(n+1))B_{n+1}
              \quad(0\le n\le3).
\]
Here the first relation is valid at all degrees,
the second only as paid.
Eliminating consecutive \(D\) gives
\[
 (\rho\alpha-\omega)B_n+
 [\rho(\gamma+1/(n+1))-\alpha]B_{n+1}
       -(\gamma+1/(n+2))B_{n+2}=0\quad(0\le n\le2).
 \tag{1}
\]
If physical 13 is active then
\(v_1=(Y-a)v_0\). Put
\(M_n=bY^n v_0,\ \lambda=1/k_0\).
The actual primitives at \(v_0\) give
\[
 (n-\lambda)M_n=n a M_{n-1},
       \qquad B_{n-1}=\lambda M_n/n,\quad 1\le n\le5.
 \tag{2}
\]

Suppose first \(a\ne0,\lambda\notin\{1,2,3,4,5\}\).
By (2) and the first veto all these moments
are nonzero, and
\(B_{n+1}/B_n=(n+1)a/(n+2-\lambda)\).
For \(m=n+1=1,2,3\), clear the two denominators
in (1); the resulting quadratic identity is
\[
 (\rho\alpha-\omega)(m+1-\lambda)(m+2-\lambda)
   +a[\rho(\gamma m+1)-\alpha m](m+2-\lambda)
   -a^2m[\gamma(m+1)+1]=0.
\]
Evaluating at \(m=\lambda-2,\lambda-1\) forces
\(\gamma=1/(1-\lambda),\alpha=-a\gamma\),
and substitution forces \(\omega=0\).
Therefore \(Av_1=\gamma(a-Y)v_1\), and
\(U_2(y_1)=0\) with \(y_1\ne\rho\) would
give \(y_1=a\); this is forbidden for the
seven individually distinct active sites.
The same regular moment derivation will be
used with \(\lambda=0\) for a quiet start.

For \(a\ne0,\lambda=3,4,5\), the singular
equation in (2) followed by backward
substitution forces \(M_1=M_2=0\), forbidden.
At \(\lambda=1\), one has \(B_n=B_0a^n\)
with \(B_0\ne0\). Substitute in (1) and
multiply by \(m(m+1)\): the quadratic
identity takes the nonzero value \(a^2\)
at \(m=-1\), impossible.

At \(a\ne0,\lambda=2\), one has
\(B_0=0,\ B_n=n a^{n-1}B_1,\ B_1\ne0\).
The affine identity in \(n\) in (1) gives
\[
  \alpha=(\rho-2a)\gamma+\rho-a,\qquad
  \omega=(\rho-a)^2(\gamma+1).
\]
Thus \(U_2(X)=(X-a)(\rho-a+\gamma(X-a))\).
Since \(y_1\ne a,\rho\) and \(a\ne\rho\),
its root \(y_1\) forces \(\gamma+1\ne0\),
hence \(\omega\ne0\).
The \(n=0\) read followed by
\(D_{n+1}=\rho D_n-B_n\) now gives
\[
 D_n=B_1\left(\frac{a^n}{(\rho-a)^2}
                        +\frac{n a^{n-1}}{\rho-a}\right),
                           \qquad 0\le n\le5.
\]
Consequently \(C_n=bY^n w_2=D_{n+1}-y_1D_n\)
has form \(a^n(c+d n)\) through \(n=4\), with
\(c=B_1(\rho-y_1)/(\rho-a)^2\ne0\).
The three genuine \(V_2\) primitive equations give
\[
 V_2(a)(c+d n)+a d V_2'(a)=a(d+c/(n+1)),
                                  \qquad n=0,1,2 .
\]
The second difference is zero on the left,
and \(a c/3\ne0\) on the right.

Finally if \(a=0\), (2) and \((B_0,B_1)\ne0\)
leave \(\lambda=1,2\). For \(\lambda=1\),
\(B_1,\ldots,B_4=0\), forbidden. For
\(\lambda=2\), only \(B_1\ne0\) among
\(B_0,\ldots,B_4\). The transition equations
give \(\alpha=\rho(\gamma+1)\),
\(\omega=\rho^2(\gamma+1)\), and
\(U_2(X)=\rho X+\gamma X^2\).
The active \(y_1\ne0,\rho\) forces
\(\omega\ne0\) since \(\rho\ne0\).
Then \(D_0=B_1/\rho^2,D_1=B_1/\rho\),
and \(D_2,\ldots,D_5=0\).
It follows \(C_1=-y_1 B_1/\rho\ne0\),
\(C_2=C_3=0\).
On \(w_3=(Y-y_2)w_2\), the ordinary
moments \(T_1=-y_2 C_1\ne0,\ T_2=0\)
make \(bY A w_3=-k_3 y_3 T_1\ne0\).
This contradicts the actual primitive \(T_2/2=0\).
The other terminal active clocks are distinct
from \(a=0\), so no division at an unpaid unit
was made.

## 4. The quiet physical-13 branch forces a Gaussian single atom

Now \(v_0=e_{13}\), with \(a\ne0\); its actual
primitives give \(B_n=b_{13}a^{n+1}/(k_0(n+1))\).
These have the regular ratios with parameter
\(\lambda=0\). The quadratic comparison just
proved gives \(y_1=a\) and \(Av_1=(a-Y)v_1\).
The repeat \(y_1=a\) is allowed; the quiet stage
and the active stage are not identified.

Rescale the two operators \(A,Y\) and all reflected
clocks by \(1/a\), replace \(w_1\) by \(a w_1\)
and regenerate its Newton shifts, and divide \(b\)
by \(B_0\). All tested words are homogeneous in
these operations. This preserves the transition
\(v_1=(\rho-Y)w_1\), the polynomial and strict
advance shapes, and the paid primitive equations.
It is only a numerical comparison, not a new
ordinary method. In the following calculations
\(y_1=1,\ B_n=1/(n+1)\) through four, with
\(s=y_2\ne1,\rho\).
The true moments of \(w_2=(Y-1)w_1\) satisfy
\[
    C_0=d,\qquad C_{n+1}=\rho C_n+
                  \frac{1}{(n+1)(n+2)}\quad(0\le n\le3).
\]
Indeed \(C_n=D_{n+1}-D_n=(\rho-1)D_n-B_n\).
Let \(T_n=C_{n+1}-sC_n\), \(0\le n\le3\),
the actual \(w_3\) moments.

The genuine three \(V_2\) primitives and
\(V_2(s)=0\), and respectively the genuine three
\(k_3\)-chain primitives, give the two
augmented determinants
\[
 E=\det\begin{pmatrix}
 C_0&C_1&C_2&C_1\\
 C_1&C_2&C_3&C_2/2\\
 C_2&C_3&C_4&C_3/3\\
 1&s&s^2&0
 \end{pmatrix}=0,\qquad
 H=\det\begin{pmatrix}
 T_1&-T_0&T_1\\
 T_2&-T_1&T_2/2\\
 T_3&-T_2&T_3/3
 \end{pmatrix}=0.
\]
Neither determinant test presumes full rank of
the underlying coefficient matrix.
Write \(\Delta(X)=10X^2-8X+1\). Exact expansion gives
\[
 -12960 H/(\rho-s)-12960 E
       =-3(s-1)\bigl(3d\Delta(\rho)+15\rho-7\bigr).
\]
Since \(s\ne1,\rho\), this gives \(3d\Delta(\rho)+15\rho-7=0\),
and \(\Delta(\rho)=0\) is impossible since
\(\Delta(7/15)\ne0\).
Substitute \(d=(7-15\rho)/(3\Delta(\rho))\).
The determinant is then precisely
\[
                         E=-\frac{\Delta(s)}
                                       {6480\Delta(\rho)^2}.
\]
Thus \(s\) is one of the two distinct nonzero roots
of \(\Delta\), the Gaussian quadratic for
\((1-X)\,dX\) on \([0,1]\).

Here it is essential to return from determinant
necessity to the **actual primitive equations**.
Let \(\mathcal C\) denote the moment functional
\(X^n\mapsto C_n\) through degree four.
The displayed moment recurrence says
\(\mathcal C[(X-\rho)q]=\int_0^1(1-X)q(X)\,dX\)
for \(q\in P_3\).
Using the solved \(d\) directly gives
\(\mathcal C[\Delta]=0\), since the divided
difference of \(\Delta\) is \(10(X+\rho)-8\).
The two true uniform weighted moments of
\(\Delta,X\Delta\) are zero, and hence
\(\mathcal C[X\Delta]=\mathcal C[X^2\Delta]=0\).
Thus \(\mathcal C\) is precisely an evaluation
functional on the two roots through degree
four. Both coefficients are nonzero: for the
linear cardinal at either root \(z\), its
\((1-X)\,dX\) moment equals its squared moment
by \(\Delta\)-orthogonality, and is positive.
It equals \((z-\rho)\) times the corresponding
\(\mathcal C\) coefficient. No sign assumption
on the original \(b\) is needed.

It follows that the actual \(T\)-moments,
\(\mathcal C[(X-s)X^n]\), are a nonzero
single atom at the other root \(z\ne0\).
The \(n=0,1\) true primitive equations on
\(w_3\) now demand both
\(k_3(z-y_3)=z\) and \(k_3(z-y_3)=z/2\).
This is the contradiction. It includes
\(\rho=0\) and does not assume any numerical
ordering of \(s,\rho,y_3\).

Run the exact SymPy `replay.py` for the
regular and singular contact identities,
both determinant computations and the
Gaussian moment check.
[FourthRationalTail.lean](FourthRationalTail.lean)
separately checks the integer determinant
grids and numerical grade budgets on stock Lean.
No ordinary tableau theorem is claimed from
those finite checks alone.
