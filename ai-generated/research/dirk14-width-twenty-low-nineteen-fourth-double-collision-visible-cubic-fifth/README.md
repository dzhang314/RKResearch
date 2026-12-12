# A visible cubic product cannot pass the fifth proper witness at fifth rank four

**Scoped theorem.** Use the true real width-twenty order-fourteen
tuple \((e_6,\ldots,e_{12})=(12,14,15,16,18,19,20)\), the proper
two-clock reverse core \(U\) of dimension three, invariant
\(K=M_3\subset U\), and outside first proper retained clock \(a\)
of the [fourth scalar family](../dirk14-width-twenty-low-nineteen-fourth-double-collision-fourth-scalar-family/README.md).
The first four distinct proper retained scalar-live labels are
\(a,b,p,d\), where the actual third uses the extra \(U/K\) clock
\(p\). Let \(h\) be the retained head, \(g\) the actual forward
cubic defect, and \(z\) the family's parameter after scaling
the fourth label \(d\) to one. Then this chart is impossible if
\[
                   f_5=4,\qquad h\odot g_{\rm retained}\ne0,
                   \qquad z\ne-2/3 .
\]
The no-weighted-zero conclusion strictly before the fifth
witness already holds at \(f_5=4,\ z\ne-2/3\) without the
visible-cubic-product hypothesis. The final exclusion includes
a separate treatment of the fourth-head-dead case \(z=-1\). It does not settle the cubic-product-zero branch,
\(z=-2/3\), \(f_5=3\), other rank tuples or the unrestricted
stage gap.

## 1. Two exact primitive fits and literal fifth-prefix support

Normalize reflected polynomial labels by \(d\ne0\), writing
\(d=1\), \(V=(x-a)(x-b)(x-p)\), \(F=JV\), and
\(B_j=J(x^j V)\). Simultaneously scaling the reflected
operator in polynomial reads by \(1/d\) preserves the caps
and diagonal-zero conclusions; this is only an algebraic
normalization, not a different original tableau.
The first four actual scalar weights have
\(h_i/\beta_i=-F(x_i)/\kappa\) with \(\kappa\ne0\).
Put
\[
 m=z/10,\qquad \lambda=2(2-z)/5,\qquad \ell_1=\lambda x+m .
\]
The family gives
\[
 B_1=\ell_1 F+m x(x-1)V,\qquad
 \lambda F=x[(1/5+2m)V-m(x-1)V'] .
\tag{1}
\]
In particular \(z,\,z+2,\,2-z\) are all nonzero. The exact
second identity we need is
\[
 \begin{split}
 B_2 &= \ell_2 F+(\alpha x+\omega)x(x-1)V,\\
 \alpha&=\frac{z}{3(z+2)},\quad
 \omega=\frac{z^2}{15(z+2)},\\
 \ell_2&=
  \frac{2(2-z)x^2}{3(z+2)}
  +\frac{4z(2-z)x}{15(z+2)}+\omega .
 \end{split}
\tag{2}
\]
For a direct check, \(m\ell_2'/\lambda=\alpha x+\omega\),
so differentiating the right side and using (1) cancels the
\(V'\) coefficient. The remaining multiplier of \(V\) is
\(\ell_2+\alpha x(x-1)+(\alpha x+\omega)[(4+2/z)x-1]=x^2\).
Both sides vanish at zero. This proves (2) over the full
guarded family, with no fit at a zero fourth head.

Let \(P_4=(x-1)V\), and let \(i_e\) be the actual next
distinct proper scalar-live witness, of clock \(e\).
Such a fifth witness exists by projected scalar integration
of the squared product of at most four proper nodal factors
times \(x^2\). The true projected primitive discrepancies
for \(P_4,xP_4\) are
\[
                    \kappa h L_4,\quad \kappa h L_5,
      \qquad L_4=\ell_1-1,\quad L_5=\ell_2-\ell_1 .
\tag{3}
\]
Indeed their caps are respectively affine and quadratic
times \(h\), through degrees four and five. Their numeric
inputs vanish through the first four witnesses. Equations
(1)–(2) give the fits there, and the first three nonzero
heads already determine both polynomials, even at \(z=-1\).
The only root \(x_*=(10-z)/[4(2-z)]\) of \(L_4\) satisfies
\[
                 L_5(x_*)=\frac{(3z+2)^2}{24(z+2)(2-z)}.
\tag{4}
\]
Thus these multipliers have no common root at \(z\ne-2/3\).
Also \(L_4(0)=m-1\ne0\), since \(z<2/3\).

Suppose a first original weighted reflected zero \(o<i_e\)
exists. In the strict prefix before \(o\), all actual proper
retained scalar labels belong to \(a,b,p,1\); both inputs in
(3) vanish. Equations (3)–(4) forbid a head-only retained
raw there (including an unweighted reflected zero). On every
scalar-live proper raw there at least one multiplier is
nonzero and gives the same exact ratio
\(h_i/\beta_i=-F(x_i)/\kappa\) at its label, including all
repeats. The degree-four commutator for \(\beta P_4\) is
identically zero: its quadratic head multiplier vanishes
at the nonzero heads \(a,b,p\), where its inputs were
zero through their witnesses. At \(o\), \(P_4(0)\ne0\);
the strict input history is zero, so the literal projected
commutator pivot forces \(\Delta_o=0\). Then
\(\kappa h_o L_4(0)=0\) forces \(h_o=0\).
This raw lies outside \(U\) and is a genuinely weighted
\(E_7\) axis.

## 2. The five-label origin sink, with its actual rank recovery

Choose the original representative \(\xi=Eh\), by subtraction
of the omitted vector in \(U\). Now the raw proper weighted
prefix through \(o\) is contained in the two core clocks \(p,s_*\)
and \(a,b,1\), at most five distinct proper labels; the third
proper label already equals \(p\). At \(o\) all the original
\(D_2,\ldots,D_6\) vanish since \(e_o\in E_7\).
The corresponding Vandermonde with powers \(1,\ldots,5\)
(or its first rows if fewer labels occur) kills the actual
weighted tap sums at each proper clock. The first origin
and original \(D_1=0\) also give the literal \(A_{oo}=0\).

On every raw noncore clock in the prefix, the just-proved
ratios make \(\xi\) proportional there to the actual ordinary
weights, including all zero-base raws. Thus to compute
\(N(C^k\xi R(Y))\) at \(o\), \(\deg R\le2\), interpolate
\(C^kR(Y)\) affinely on the two core clocks. All remaining
errors are noncore clock-local multiples of the actual
weighted inputs with zero raw tap sums. The affine head
advances from \(M_5\) into \(M_6\) and vanishes at \(o\);
the \(U\) inputs also advance into \(M_6\). Hence
\(C^k w_o\in E_7\) for every \(k\), where \(w_o=Ae_o\).
All its ordinary clock moments are zero by the actual weighted
sums. By the same anchored scalar test and invariant exit as
in the [four-label sensor](../dirk14-width-twenty-low-nineteen-fourth-double-four-label-prefix-zero-sink/README.md),
the full clock span of \(w_o\) lies in the maximal invariant
pure \(Z\subset F_6\). All later forward raw axes off the
proper-label set are unweighted, head-dead, and in \(F_6\).
The genuine mark also gives \(F_6(o)=F_7(o)=0\) and
the anchored scalar cardinal \(G=xL_7'/56\).

At \(f_5=4\), saturation of the true \(F_5\) backward cap
\(Z+w\mathcal P_{3-\dim Z}\) gives \(Z\subset F_5\), hence
\(w_o\in F_5\). The original true backward cap also gives
\[
                         F_3\subset Z+w\mathcal P_{1-\dim Z}.
\]
Indeed \(F_3\subset F_4\) and \(CF_3\subset F_4\); apply
the same polynomial uniqueness to the paid
\(F_4\subset Z+w\mathcal P_{2-\dim Z}\).
If that cap has no head the claim is immediate.

Here use a grade-three sensor: take \(f\in E_3\) vanishing
on all strictly earlier forward rows than \(o\), with
scalar model \(P\), \(\deg P\le3\). Let \(\Omega\) have
the \(n\le5\) distinct proper-prefix forward clocks as roots.
None is forward one. Multiply by \(\Omega(C)\) in grade
at most eight and clear later off-support raw axes by the
paid \(F_6\) axes. The same \(E_8\) remainder applies because
\(\Omega(C)F_3\subset Z+w\mathcal P_{6-\dim Z}\). So
\[
             \Omega P=G\eta,\quad
             \eta(1)=\Omega(1)f_o,\quad
             \deg\eta\le n-4\quad(f_o\ne0).
\]
At \(o\), \(Af,ACf,AC^2f,AC^3f\) actually vanish by the
strict input zeros and \(A_{oo}=0\). Their grades four
through seven have vanishing pure parts there, giving
\(\int_0^1 x^j P=0\) for \(0\le j\le3\).
For \(n\le3\) the degree bound forbids \(f_o\ne0\).
For \(n=4\), the nonzero constant \(\eta\) requires all
four roots in \(G\); multiply \(P\) by one removed
linear factor and use the
[old 35-triple determinant](../dirk14-width-twenty-low-nineteen-fourth-double-three-proper-core-early-zero/README.md#3-exact-characteristic-zero-transfer-and-fixed-replay).
For \(n=5\), two misses are impossible, one cancels
from \(\eta\) (leaving the preceding four-root case),
and with no misses multiplying by two factors reduces
to a triple with the same affine multiplier. The
moments through degree three pay the first two tests
of the multiplied input. No new quadruple or quintuple
calculation is asserted. Thus \(f_o=0\).

Take a true row relation \(\zeta\) supported at or before
\(o\) in forward order, \(\zeta_o=1\), annihilating \(E_3\).
The update \(A'=A-w_o\zeta^{\mathsf T}\) is lower triangular,
keeps the clocks, and zeros its entire column \(o\).
The first possible rooted change is in grade five, and
\(w_o\in F_5\). Differences at every grade \(j\le13\)
therefore lie in the **old \(F_j\)**: true unary advances
and the update give the inductive unary rule, and any
positive-factor product term with a changed pure factor
is pure in the sum of its grades. This also handles
multiple changes; they are not discarded. The original
ordinary weights kill those pure differences, giving
full order fourteen. Hence all \(E'_j\subset E_j\).

The rank recovery does not assume \(F'_5=F_5\).
First move the zero-column marked row to true forward
terminal if necessary (or evaluate ranks in the original
labels); it is weighted and the move is lower triangular.
The [width-independent lower grade gains](../dirk14-width-twenty-original-terminal-rank-ingress/README.md#2-uniform-width-20-caps-and-terminal-alternatives)
give \(e'_6\ge12,\ e'_7\ge14\): the unchanged
\(f'_3=1\) pays the first via \(f'_6\ge f'_3+4\),
and the ordinary seventh floor is general. Thus
\(E'_6=E_6,E'_7=E_7\).
The true original steps \(E_8=E_7+CE_7\),
\(E_9=E_8+CE_8\) follow from the degree-two and degree-one
reverse head exit kernels \(M_5,M_4\), respectively.
As the clock is unchanged, these two old spaces are
contained in the new ones and hence equal.

Similarly \(E_{10}=E_9+CE_9+AE_9\): its annihilator
consists of \(m\in M_4\) with \(Ym,Nm\in M_4\).
The first condition leaves \(U\); the second is
the zero affine slope of the true \(N\)-advance
on \(U\), with kernel \(K\) by the original buried-weight
result. Also \(E_{11}=E_{10}+CE_{10}+AE_{10}\).
The analogous kernel within \(K\) contains \(M_2\) and
is proper: if \(NK\subset K\), the causal \(K\)-quotient
would have both exact scalar \(x,x^2\) primitives
(\(D_2,D_3\in K\) and omitted advances in \(K\)),
forcing two different diagonals at its first nonzero
proper scalar witness. Thus that kernel is exactly
\(M_2\). Both original advance generations are
contained in the new spaces because \(A-A'\) has
image in \(\mathbb Rw_o\subset E'_6\). This proves
\(E'_{10}=E_{10}, E'_{11}=E_{11}\).
The [global full-\(E_{12}\) theorem](../dirk14-width-twenty-deficient-twelfth-complete/README.md)
now pays \(E'_{12}\). The rank tuple, \(U\), and the
actual \(E_7\) axis mark persist with a true terminal-one
sink. The actual terminal mark is contradicted at
[fifth rank three](../dirk14-width-twenty-low-nineteen-fourth-double-terminal-one-marked-fifth-three-complete/README.md)
and at
[fifth rank four](../dirk14-width-twenty-low-nineteen-fourth-double-terminal-one-marked-fifth-four-complete/README.md).
Therefore there is no original weighted zero before \(i_e\).

## 3. The fifth marked cut is independent in the stated branch

Now the preceding prefix support and uniform head ratios
hold strictly before \(i_e\). The true commutator for
\(\beta P_4\) is zero as above; its input history is
strictly zero before \(i_e\), and \(P_4(e)\ne0\). Hence
the fifth retained diagonal is zero. Head death at the
fourth, \(z=-1\), needs a separate fifth-head check.
In that case
\[
 V=x^3-\tfrac32x^2+\tfrac35x-\tfrac1{20},\qquad
 F=\tfrac1{12}x(x-1)V'.
\]
If the fifth head died too, the two actual primitive
outputs \(JP_4(e),J(xP_4)(e)\) would both be zero.
Their coefficients on \(F\) and \(x(x-1)V\) from
(1)–(3) have determinant
\[
     (\ell_1-1)(\alpha x+\omega-m)-m(\ell_2-\ell_1)
                         =-(x-1)(6x-5)/30 .
\]
Since \(e(e-1)V(e)\ne0\), this requires \(e=5/6\).
But there \(\ell_1-1=m=-1/10\) and
\(V'(5/6)/12+V(5/6)=1/432\), so \(JP_4(5/6)\ne0\).
The fifth head is thus live in the only fourth-dead case.

The true grade-\((3,6)\) pairing puts \(\xi\odot g\in M_7\),
and its projected trace is \(h\odot g_{\rm retained}\).
By the [true cubic mark](../dirk14-width-twenty-low-nineteen-fourth-double-third-p-zero-cubic-anchor/README.md)
every scalar-live retained row has original cubic zero.
There are four distinct head-live scalar witnesses (the
first four if \(z\ne-1\), otherwise \(a,b,p,e\)).
Hence the nonzero \(h\odot g_{\rm retained}\) cannot be
in \(h\mathcal P_3\), by four polynomial roots.
The genuine projected rank is five, so
\[
               \pi M_7=h\mathcal P_3+
                          \mathbb R(h\odot g_{\rm retained}).
\tag{6}
\]
The second summand has zero value at **all** scalar-live
witnesses, not only at the first few.

Take the marked input \(\beta P-h R\), \(P\in x\mathcal P_5\),
\(R\in\mathcal P_2\). Four conditions \(P(x_i)=W_i R(x_i)\)
for the earlier proper labels \(a,b,p,1\), with
\(W_i=h_i/\beta_i\), clear every actual strict-prefix row:
no head-only or weighted-origin row remains, and all
ratios on each repeated weighted label agree.
There are at least \(6+3-4=5\) dimensions in this input bank,
and its projection to \(P\) is injective by the three
distinct nonzero heads \(a,b,p\). The fifth explicit diagonal
makes the actual numeric advance zero through \(i_e\).
The true primitive discrepancy lies in \(\pi M_7\): original
input degree six reaches \(M_7\), the mark advances from
\(M_6\), and the omitted \(U\)-inputs only reach \(M_5\).
By (6), its image on the five weighted witness evaluations
has rank at most four. Thus a nonzero \(P\) survives with
all five primitive values zero, hence
\[
                             JP=\gamma x^2(x-1)V(x)(x-e),
                   \qquad \gamma\ne0 .
\]
If \(z=-1\), the input condition at the head-free fourth
requires \(P(1)=0\), contrary to differentiating this formula.
Otherwise all four earlier heads are nonzero. Differentiating
there and taking the highest divided difference of \(R\)
on the four nodes gives
\[
             \sum_{x_i=a,b,p,1}\frac{x_i^2(x_i-e)}{F(x_i)}=0 ,
\tag{7}
\]
using the fixed common scale \(W_i/F(x_i)\).

Put \(C_0=-m/\lambda\ne0\). On the three roots of \(V\),
\(F(x_i)=C_0 x_i(x_i-1)V'(x_i)\) by (1).
The degree-one sums \(\sum x_i/V'(x_i)=\sum1/V'(x_i)=0\)
and \(\sum[(x_i-1)V'(x_i)]^{-1}=-1/V(1)\)
therefore give for their part of (7)
\(-(1-e)/(C_0 V(1))\). The fourth term is \((1-e)/F(1)\).
As \(e\ne1\) and \(V(1)\ne0\), (7) gives \(F(1)=C_0
V(1)\). By (1), \(\lambda F(1)=(1/5+2m)V(1)\);
hence \(m=-1/15\), precisely the excluded \(z=-2/3\).
This closes the stated visible-cubic-product branch.
No arithmetic or Lean execution is used.
