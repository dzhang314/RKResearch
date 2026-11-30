# Complete exclusion of the invariant \(f_6=6\) chart with two ERK12 zero weights

**Result.** There is no strict real explicit eighteen-stage ordinary
order-twelve tableau with exactly two physical zero output weights
for which \(f_6=6\) and the genuine pure space \(F_6\) is invariant
under multiplication by the clock \(C=\operatorname{diag}(c)\).
This does not address noninvariant \(F_6\), the \(f_6=7\) two-zero
alternatives, or larger zero-weight sets. The unrestricted width
floor remains eighteen.

We use grade = rooted size minus one, \(B=\operatorname{diag}(b)\),
and the paid spaces \(E_j,F_j,L_j\). The
[invariant cubic dispatch](../erk12-eighteen-two-ghost-invariant-cubic/README.md)
gives the entire literal zero-weight plane
\(G=F_3=\langle e_2,e_3\rangle\) and
\[
          BF_6=L_5=hP_3(c),\qquad L_4=hP_2(c),\qquad L_3=hP_1(c).
\]
Here \(h=2b(I-C)A-b(I-C)^2\) and \(P_j\) means scalar polynomials
of degree at most \(j\). Exactly four distinct numerical labels
are active in \(h\), all on living coordinates and none at the
literal origin or terminal. Write \(S_\lambda\) for the actual
support of \(h\) on each such label \(\lambda\), and
\(w_i=h_i/b_i\ne0\) on \(S_\lambda\). The living projection of
\(F_6\) has one actual local line \(\mathbb R w|_{S_\lambda}\)
at each of these four labels. We call a living row outside these
four supports dormant, even if its numerical clock is shared
with a support. Every dormant has zero \(F_6\) reads.
The actual origin and terminal are living dormants at clocks
0 and 1. At least two of the four supported profiles are
nonconstant on their actual nonzero amplitudes by the cited
dispatch. Such a profile is called exceptional below.

## 1. The live quartic rank is two

Take the first two distinct nonzero physical living clocks \(u,v\)
in chronological order. At least two exist by the ordinary scalar
moment Gram (at least six distinct numerical labels with nonzero
pooled ordinary score are required). These receiving rows need
not be dormant. For the two scalar profiles \(K_0=X(X-u)\),
\(K_1=X^2(X-u)\), use the genuine grade-three input
\[
                 K_i(c)-K_i(c_2)e_2-K_i(c_3)e_3 .
\]
The ghost axes are available at precisely this grade.
Both inputs vanish at each physical predecessor of the relevant
receiver: actual ghost coordinates were individually removed, and
the earlier living clocks are 0 or \(u\). Thus the genuine
grade-four pure error of their advances has reads
\(-JK_i(u),-JK_i(v)\), where \(J\) is primitive from zero.
The corresponding \(2\times2\) determinant is
\[
                            -u^3 v^2(v-u)^2/24 \ne 0 .
\]
The two living pure directions are independent. Since the true
\(F_4\) also contains \(G\) and \(f_4\le4\) by strict growth
to \(f_5=5\), \(f_4=4\) and \(\dim BF_4=2\).

## 2. A marked third moment vanishes at every quartic-visible fibre

By genuine pairing, \(BF_4\subset L_4=hP_2(c)\). The four
distinct active labels separate that polynomial space. Therefore
there is a unique two-dimensional coefficient space \(D\subset P_2\)
such that every living \(F_4\) read is \(w R(c)\) on the support
and zero at a dormant, for \(R\in D\).
A label is called visible in this paragraph if some \(R\in D\)
is nonzero there; at most one label is not visible because two
independent quadratics cannot have two distinct common roots.

For each active label put
\[
        m_\lambda=\sum_{i\in S_\lambda} b_i w_i^3 .
\]
For all \(R,S\in D\), take genuine \(F_4\) lifts of both profiles.
Their product is a genuine grade-eight pure.
The actual rows \(h,Ch\) annihilate this grade by the paid
\(L_2,L_3\) rules, irrespective of the pure lifts' ghost values:
\(h\) is zero on both ghost coordinates. Thus
\[
  \sum_\lambda m_\lambda R(\lambda)S(\lambda)=0,\qquad
  \sum_\lambda \lambda m_\lambda R(\lambda)S(\lambda)=0.
\]
The invisible labels may simply be discarded in both sums.
If the remaining support of nonzero \(m_\lambda\) has at most
two labels, take one \(R\) nonzero on all those labels (possible
over the reals by avoiding finitely many proper linear kernels)
and use the two Vandermonde equations with \(S=R\).
If there are at least three such labels, the evaluation of \(D\)
on them has rank two, because a degree-two polynomial vanishing
at three distinct clocks is zero. For the nondegenerate diagonal
form with entries \(m_\lambda\), this actual two-space is totally
isotropic by the first equation. Three support labels are thus
impossible by dimension. On four support labels the two-space
would equal its orthogonal complement. The second equation
would then make it invariant under the diagonal matrix of the
four distinct clocks. Interpolating in that diagonal matrix
would put a literal coordinate vector of self-pairing
\(m_\lambda\ne0\) in the two-space, contradiction.
In all cases \(m_\lambda=0\) at every visible label.

At each \(S_\lambda\), the first and second local marked sums
\(\sum b_i w_i\) and \(\sum b_i w_i^2\) are already zero:
the localized \(B F_6\) row kills constants and \(F_6\) itself
by the [invariant pairing transfer](../erk12-eighteen-two-ghost-invariant-cubic/README.md#1-invariance-forces-the-full-ghost-plane-and-the-exact-four-fibre-room).
A constant group therefore has ordinary pool zero and costs at
least two physical living rows. A nonconstant group costs at
least three rows, and if visible it costs at least four using
\(m_\lambda=0\). To see these costs directly, if there are at
most \(q\) distinct nonzero amplitudes and local marked moments
through \(w^q\) vanish, Vandermonde with the nonzero first-power
factor kills every pooled weight for each separate amplitude.
Every such amplitude would then need at least two nonzero
physical weights. Otherwise the number of distinct amplitudes
already exceeds \(q\). Use \(q=2\) or 3 as appropriate.

## 3. The only surviving count is exactly seven fixed Lobatto sites

Let \(e\ge2\) be the number of exceptional (nonconstant) fibres.
There is at most one quartic-invisible fibre. If none of the
\(e\) exceptions is invisible, their row costs together with
the constant pair costs leave at most \(8-2e\) living dormant
rows among the sixteen living rows. If one exception is invisible,
the corresponding upper bound is \(9-2e\).
Every scalar scored label must arise from a dormant row or
one of the \(e\) exceptional labels. Thus using an individual
token for each dormant row and one token for each exceptional
fibre bounds the number of possible scalar scores by
\(8-e\) or \(9-e\).

Six or fewer scored labels cannot include either literal endpoint:
if 1 is scored, use the positive polynomial
\((1-X)\prod_{\xi\ne1}(X-\xi)^2\) over the other scored labels;
if 0 is scored, use \(X\prod_{\xi\ne0}(X-\xi)^2\).
Each test has degree at most eleven and zero values on every
scored label. If there were at most six scores, both of the
separate physical dormant endpoint tokens would therefore
be wasted, giving at most \(9-e-2\le5\) scores. The ordinary
squared-hull Gram excludes five or fewer. So there are at
least seven scored labels. The preceding row bounds now
force equality everywhere: **exactly two exceptional
fibres**, one visible with exactly four living rows, one
invisible with exactly three, two constant pairs, and exactly
five distinct living dormants including the endpoints. All
five dormant labels and both exceptional labels are mutually
distinct and scored. The neutral pair clocks may still
coincide with dormant clocks. At each exceptional label
the amplitudes are distinct from one another, since fewer
distinct amplitudes and the relevant marked moments would
kill its ordinary pooled score.

The seven scored labels are exactly the fixed seven-node
Lobatto grid. Indeed its monic hull is \(X(X-1)D_5(X)\),
where the degree-five interior hull is determined by
orthogonality to \(P_4\) for the positive measure \(X(1-X)\,dX\).
Those five equations are the paid degree-eleven quadrature
tests and their Gram is nonsingular. The interior hull,
up to normalization, is
\[
                D_5=132X^5-330X^4+300X^3-120X^2+20X-1 .
\]

## 4. Two actual exceptional clocks fail the 60-case Lobatto cut

Let \(\rho,\sigma\) be the exceptional clocks.
On the actual separated \(E_5=P_5(c)\oplus F_5\) bank,
impose numerical zero on every head support, the two
literal ghost reads, and the physical origin. This costs
at most nine equations: two per exceptional fibre, one
per constant fibre, two actual ghost reads, one origin
read. This follows because the actual restrictions of
\(F_5\) and \(F_6=F_5+CF_5\) agree at a fixed clock on
each support, while nominal evaluation is constant
there. The pure \(F_5\) room is injected by these tests:
it otherwise already vanishes off the heads on living
coordinates, and both ghosts are tested. Thus the
scalar models \(\mathcal K\) of the numerical zero
bank have dimension at least two. Every such model
has \(K(0)=K(\rho)=K(\sigma)=0\). At an exceptional
support its constant read is independent of the pure
local line, so literal numerical zero forces the
corresponding model evaluation to be zero.

Let \(u,v\) now be the first two actual nonzero
living **dormant** clocks in chronological order.
They are two different interior Lobatto roots, distinct
from \(\rho,\sigma\), because the literal terminal is
last and the other three nonorigin nonterminal
dormant labels are distinct interior scores. At \(u\),
every strict predecessor of an input in the zero bank
reads zero, and every \(F_6\) pure read at \(u\) is zero.
Therefore \(JK(u)=0\) on \(\mathcal K\).
The space \(S=X(X-\rho)(X-\sigma)P_2\) has dimension three.
The additional primitive condition at \(u\) is independent
on \(S\), as shown by
\(K=X(X-\rho)^2(X-\sigma)^2\in S\) with positive
primitive at nonzero \(u\) by the anchored quadratic
Gram. Consequently \(\mathcal K=\{K\in S:JK(u)=0\}\).
At \(v\) the only potentially nonzero predecessor among
these actual inputs is the living dormant at \(u\).
This gives \(JK(v)=tK(u)\) on \(\mathcal K\), for the
actual tap into \(u\). Both actual ghost reads remain
individually zero. Factoring through the one primitive
on \(S\) gives
\[
                    JK(v)=\alpha JK(u)+tK(u)\quad(K\in S).
\]
For \(K_j=X^{j+1}(X-\rho)(X-\sigma)\), \(j=0,1,2\),
the determinant with columns \(JK_j(u),K_j(u),JK_j(v)\)
must vanish.

The exact split-prime check at 181 rejects it. The five
distinct residue roots of \(D_5\) are
\(52,81,91,101,130\); the leading coefficient 132 and
all primitive denominators \(2,\ldots,6\) are units.
There are 60 assignments: ordered distinct \(u,v\)
and unordered \(\rho,\sigma\) from the remaining
three roots. Every determinant is nonzero, with
product \(105\bmod181\).
This checks all characteristic-zero algebraic choices,
not merely some approximations to real roots: the product
over all 60 assignments is symmetric in the five roots
and is a polynomial in their elementary symmetric
functions with coefficients in the localization of
\(\mathbb Z\) at 181. Its reduction is the stated nonzero
residue because the normalized degree-five polynomial
splits without repetitions there. Thus the product in
characteristic zero is nonzero, and no individual
assignment can give the necessary determinant zero.

The contradiction completes the invariant \(f_6=6\)
two-zero case. The standalone checks verify the cubic
two-row determinant and the finite split-prime gate.
The dependencies and rooted flags remain a written
proof, not a complete native Lean width theorem.

