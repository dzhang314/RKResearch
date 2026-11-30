# The final sole-internal-ghost cubic fit is impossible at ERK12 width eighteen

**Result.** There is no real ordinary order-twelve strictly explicit
eighteen-stage tableau with exactly one zero output weight. In this
packet the only new RK exclusion is the final sole-internal-ghost
cubic chart. The previously excluded sole-origin, lower-rank, and
noncubic charts are listed in the scope ledger below. Combined with
the all-live exit, any real width-eighteen solution must have **at
least two zero output weights**. The unrestricted real lower bound
remains eighteen.

Use the actual forward and weighted reverse constraints of the
[cubic-room packet](../erk12-eighteen-sole-ghost-cubic-room/README.md).
In its last case, the ghost is physical 2, \(d=d_2e_2\), and
\((f_3,f_4,f_6)=(2,4,7)\). The genuine cubic pure \(v=Ae_2\)
has a degree-exactly-three polynomial fit \(P\) on twelve distinct
living head singletons and vanishes at the five distinct living
dormant singletons. The five dormant rows include the two literal
endpoints. An affine pole of the fitted head \(w\) is noneffective
and coprime to \(P\); the other possibility is a constant pole
denominator. No numerical sorting of the physical rows is assumed.

## 1. Three actual scalar gates

Center clocks at \(T=2X-1\). Write \(u,m,z\) for the three
literal nonendpoint dormant clocks in *physical* chronological
order in this centered coordinate, and
\[
 G(T)=(T-u)(T-m)(T-z),\qquad P(T)=T^3+aT^2+bT+c.
\]
Here the scalar \(b\) is the linear coefficient of \(P\), not a
tableau weight. Monic rescaling simultaneously scales the genuine
cubic fitted column. The real numbers \(u,m,z\) are pairwise
distinct and distinct from \(-1,1\); we do not require them to
belong to \((-1,1)\).

The true forward advance of \(X(P-v)\) is exact at every
living dormant, with the physical ghost coordinate of its input
cleared by \(e_2\). It vanishes numerically at the first dormant
interior, \(u\), by strictness. On the actual living weighted reverse,
the reflected \((1-X)(P-v)\) has the corresponding paid primitive
exact at the last physical dormant interior, \(z\). This uses the
true backward rows through \(L_5\), not an ordinary order assertion
for the living reverse. Thus, in centered coordinates,
\[
   \int_{-1}^{u}(T+1)P(T)\,dT=0,\qquad
   \int_z^1(1-T)P(T)\,dT=0.                              \tag{1}
\]

Set \(H_5(T)=(T^2-1)G(T)\). The genuine symmetric gate in the
cubic-room packet is
\[
 \iint P(T)P(U)\frac{H_5(T)-H_5(U)}{T-U}\,d\mu(T)d\mu(U)=0,
 \qquad d\mu=dT/2\quad(-1\le T\le1).                    \tag{2}
\]
In brief, on the five literal dormant rows \(x_i\), put
\(p_i=b_i P(x_i)\) and \(N_{ij}=p_i A_{ij}P(x_j)\), using
the centered measure for the scalar integrals. The two exact
forward and reverse primitives for \(P,XP\) give
\((N+N^{\mathsf T}-p p^{\mathsf T})1=
 (N+N^{\mathsf T}-p p^{\mathsf T})x=0\).
The true ghost-cleared \(X^2(P-v)\) is grade five, and its
genuine advance is grade six. Their ordinary paid product
kills the quadratic-by-quadratic read of that symmetric matrix.
Since its strict lower part has diagonal zero, barycentric
interpolation on the five distinct actual clocks gives
\(\sum_i p_i^2 H'_5(x_i)=0\). Applying the exact dormant
\(P\)-weighted scalar rule to the divided difference of \(H_5\)
twice gives (2). Affine centering changes only a common
nonzero scale. This is not the stronger assertion that the
whole true grade-six error vanishes at a dormant.

## 2. The physical Legendre pencil and a linear symmetric row

The formal signed scalar residue from the twelve actual heads
is supported on \(Z(P)\) through degree eleven, including
derivatives if necessary. Thus \((T^2-1)P(T)G(T)\) is orthogonal
to degrees through three for \(\mu\). The cubic-room packet
proves that no root of \(P\) is one of the five literal dormant
clocks, and that the resulting six-degree factor \(PG\) has a
nonzero Legendre-six coefficient. The latter is a genuine
terminal-leakage conclusion: if the extra sixth-grade pure
vanished at the terminal, both literal endpoint models would
normalize, leaving \(PG\) a linear multiple of the fixed
five-node Lobatto factor. Virtual residue uniqueness and the
first omitted-factor primitive then contradict strictness.

In fact the nonzero Legendre-six coefficient can also be
read directly from the scalar support in this final chart.
Write
\[
 \begin{split}
 L(T)&=(231T^6-315T^4+105T^2-5)/16,\\
 D(T)&=(33T^5-30T^3+5T)/8=L'(T)/21.
 \end{split}
\]
Then \(L,D,TD\) span the degree-at-most-six room with the four
\((1-T^2)d\mu\) orthogonality tests, by their independence and
integration by parts. If \(PG\) were a linear multiple of \(D\),
the additional factor gives at most one extra numerical scalar
evaluation or one repeated \(D\)-root. At a foreign virtual
root of \(P\), its scalar residue is nonzero; at a repeated
virtual root its highest derivative coefficient is nonzero.
This follows from the ordinary residue numerator being
nonzero at every root of \(P\) in both pole branches. The head
residue and the dormant contributions cannot cancel such
a foreign evaluation or leading derivative: no dormant
coincides with a root of \(P\). Hermite interpolation through
degree seven separates these reads from the standard
seven-node Lobatto rule, contradicting scalar order eleven.
So in this case \(P\mid D\), with at most one potentially
foreign dormant interior. At least one of \(u,z\) is then a
fixed omitted \(D\)-root, contradicting (1) by the already
checked [fixed omitted-factor gate](../erk12-eighteen-aligned-endpoint-fit/README.md).

Normalize the nonzero Legendre coefficient to one, obtaining
\[
                  F=L+(hT+k)D=\lambda P G,\quad \lambda\ne0.
\]
Since \(L\) has no root in common with its derivative, \(F\)
has no root in common with \(D\). In particular \(D(u)D(z)\ne0\).
The degree of \(F\) is still exactly six; no degree drop is
allowed by the actual cubic and the three distinct interiors.

Put \(Q=(T^2-1)F=\lambda P H_5\). In (2) replace the numerator
by \(P(T)Q(T)-P(U)Q(U)\), allowing the common scale \(\lambda\).
The difference is
\[
                (P(T)-P(U))(Q(T)+Q(U)).
\]
After division by \(T-U\) it integrates to zero because
\((P(T)-P(U))/(T-U)\) has degree at most two in each variable
and \(Q\) is orthogonal through degree three. Thus (2) is
now **linear in the cofactor \(P\) for fixed \(F\)**. For a
monomial \(T^j\), the divided-difference moment is
\(\sum_{i=0}^{j-1}\mu_i\mu_{j-1-i}\), where \(\mu_i=0\) for
odd \(i\) and \(\mu_i=1/(i+1)\) for even \(i\).
Substituting \(P(T)(T^2-1)(L(T)+(hT+k)D(T))\) and scaling
by \(3150\) gives the single linear row
\[
           (19a+15c)k+(19h-21)b+31h-49=0.               \tag{3}
\]
This reduction requires neither the middle chronological
leakage gate nor any reality or simplicity of the virtual
roots of \(P\).

## 3. Exact projection and its nonvanishing guards

Let \(D_0=8D,L_0=16L\), and for formal independent \(u,z\) write
\[
 S=2D_0(u)D_0(z),\quad
 H=\frac{L_0(z)D_0(u)-L_0(u)D_0(z)}{u-z},\quad
 K=\frac{zL_0(u)D_0(z)-uL_0(z)D_0(u)}{u-z}.
\]
These are integer polynomials. Evaluation at the two actual
distinct roots of \(F\), with \(S\ne0\), gives \(h=H/S,k=K/S\).
The exact integer quartic
\[
       M(T)=\frac{S L_0(T)+2(HT+K)D_0(T)}{(T-u)(T-z)}
            =\sum_{j=0}^4 A_j T^j
\]
has leading \(A_4\ne0\) at any actual survivor because \(F\)
has degree six. At the actual middle root \(m\), \(M(m)=0\).
Synthetic division by \(T-m\) gives
\[
            A=A_3+A_4m,\quad B=A_2+mA,\quad C=A_1+mB,\qquad
            (a,b,c)=(A,B,C)/A_4.
\]
No inverse by a potentially vanishing virtual value is used.

Dividing the two equations (1) by their nonzero endpoint
squares, then clearing \(60,A_4\), and clearing \(S,A_4\)
in (3), yields the three integer polynomials in \((m,u,z)\):
\[
\begin{aligned}
 f &= (15u^2-10u+5)A+(20u-10)B+30C+(12u^3-9u^2+6u-3)A_4,\\
 g &= (15z^2+10z+5)A+(20z+10)B+30C+(12z^3+9z^2+6z+3)A_4,\\
 s &= (19A+15C)K+(19H-21S)B+(31H-49S)A_4 .
\end{aligned}
\]
Thus \(M,f,g,s\) have the same true finite \(m\).
For \(i=f,g,s\) form \(r_i=\operatorname{Res}_m(M,i)/A_4^4\).
The divisions are **exact integer polynomial divisions**;
their resulting \((u,z)\) bidegrees are
\((24,12),(12,24),(32,32)\), respectively.
All three \(r_i\) vanish at the actual \((u,z)\).
The resultant implication for a common finite root is
still valid at a specialization with lower polynomial
degree (one uses the symbolic Sylvester determinant).

The two integer projections
\[
    T_0=\operatorname{Res}_z(r_f,r_g),\qquad
    T_1=\operatorname{Res}_z(r_f,r_s)
\]
have exact characteristic-zero degrees \(720,1140\).
Both are *actually* divisible by \(D_0(u)^{36}\) in
\(\mathbb Z[u]\); those divisions are replayed in
characteristic zero, not inferred from a modular gcd.
Their quotients \(W_0,W_1\) must both vanish since
\(D_0(u)\ne0\). They have degrees \(540,960\), which
are preserved modulo \(17\) with respective leading
residues \(9,13\). Their reductions have gcd \(1\).
Gauss's lemma and the two nonzero leading residues now
exclude a nonconstant characteristic-zero common factor.
Indeed any primitive common factor would retain its leading
degree on reduction, as would the two complementary
factors. This forbids a common finite real root \(u\).
No finite-fibre specialization, sign ambiguity, or
restriction on actual clock positions is used.

## 4. Replay and scope ledger

Run **python replay.py** with python-flint 0.9.0. It checks
the rational coefficient rows, performs the two levels of actual
integer resultants, verifies every exact division and true
degree, and checks the source of the modular certificate.
The standalone module **ScalarCertificate.lean** kernel-checks
the rational symmetric coefficient rows, the two guarded leading
residues, and a packed coefficientwise Bézout witness modulo 17.
It does not formalize the integer resultant provenance or the
rooted RK deductions. The packing uses base \(2^{20}\), larger than
the maximum sum of integer convolution coefficients; the checked
lengths and \(0,\ldots,16\) bounds make evaluation carry-free.

For the total one-zero conclusion, the earlier
[sole-origin exit](../erk12-eighteen-sole-origin-ghost-exit/README.md)
rules out a zero literal origin; a zero literal terminal trims below
the ordinary width-eighteen floor. For a sole internal zero,
the [rank-four-complete packet](../erk12-eighteen-sole-ghost-r4-complete/README.md)
handles \(f_6=6\). At \(f_6=7\) the
[seven-live-defect ingress](../erk12-eighteen-sole-ghost-seven-live-defect/README.md)
forces the true defect to be \(d_2e_2\); the
[three-quartic exit](../erk12-eighteen-sole-ghost-three-quartics/README.md)
forces \(f_4=4\). The
[cubic-square](../erk12-eighteen-sole-ghost-cubic-square/README.md)
and [dormant-Hankel](../erk12-eighteen-sole-ghost-dormant-hankel/README.md)
packets exclude \(f_3=3\). At \(f_3=2\), the
[column-square](../erk12-eighteen-sole-ghost-column-square/README.md),
[small-head census](../erk12-eighteen-sole-ghost-small-head-census/README.md),
[polynomial-fit](../erk12-eighteen-sole-ghost-polynomial-fit/README.md),
and [rational-pole](../erk12-eighteen-sole-ghost-rational-poles/README.md)
pieces leave this one cubic room. The unrelated
[all-live ledger](../erk12-eighteen-common-root-causal-exit/README.md)
handles zero invisible weights. No premise or conclusion is
claimed here for tableaux with two or more zero weights.
