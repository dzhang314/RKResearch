# A six-stage paid leaf-six entrance cannot replace the old seven-stage bank

No strictly explicit real Runge–Kutta tableau with at most six stages satisfies
both:

1. all ordinary rooted conditions through size five;
2. the size-six conditions obtained by attaching a new leaf **at the root**
   of each size-five tree.

Weights and clocks may be arbitrary real numbers, including zero weights,
zero or repeated internal clocks, and negative weights. The proof does not
assume ordinary order six or cite a minimal-stage result for it.

This closes one tempting way to lower the [exact real 21-stage order-twelve
splice](../erk12-twenty-one-real/README.md) to 20. Its nine-row forward bank
consists of an old seven-row seed, its physical output at 1 and a true
midpoint. For the cubic decoder, all it uses of the old seed is the two
literal reads at 0 and 1 and the actual ordinary and clock-weighted reads
\(b,bC\) through size five. If a six-row old seed paid those two reads, its
physical output would be an honest row through size six at 1. The cubic
decoder residual on size-five trees would be a multiple of
\[
K(X)=X(X-1)(X^2-X+1/5).
\]
Indeed the residual would have zero endpoints and zero zeroth and first
moments. The primitive of \(K\) vanishes at \(1/2\), giving the same honest
midpoint and a quartic decoder through size five in eight forward rows.
The theorem excludes this specific replacement (not all eight-row
decoders or all width-20 order-12 methods).

## True rooted consequences

Let \(c=A\mathbf1\), \(C=\operatorname{diag}(c)\), and let \(b\) be the output
row. Products and powers of vector entries below are pointwise. Write
\[
 e=Ac-c^2/2,\qquad f=Ac^2-c^3/3,\qquad g=Ae,\qquad
 u=Ac^3-c^4/4.
\]
For a rooted tree \(t\), let \(\Phi_t\) be its actual RK derivative vector
and \(\gamma_t\) its tree factorial. In this convention
\(\Phi_{[t_1,\ldots,t_k]}=\prod_j A\Phi_{t_j}\) and
\(\Phi_\bullet=\mathbf1\). The two hypotheses say
\[
 b C^j\Phi_t=\frac{|t|}{\gamma_t(|t|+j)}
 \quad\left(1\le |t|\le5,\quad 0\le j\le 6-|t|\right).
\]
For total size at most five these are ordinary conditions; for total
size six and \(j\ge1\) they are exactly the leaf tests stipulated above.
In particular \(b c^j=1/(j+1)\) through \(j=5\).
The following are true homogeneous rooted consequences:
\[
\begin{array}{c|c}
\text{vector}&j\text{ with }b C^j v=0\\ \hline
e&0,1,2,3\\
f,g&0,1,2\\
e^2,\ u,\ Ag,\ A(Ce)&0,1 .
\end{array}
\]
For example, \(e^2=(Ac)^2-c^2Ac+c^4/4\) is a combination of genuine
size-five trees, not a separate simplifying assumption.

Let \(V_4\) be the span of the actual derivative vectors through size
four. It contains \(1,c,c^2,c^3,e,g\). If \(V_4\) is the whole raw
coordinate space, then
\[
 bA=b(1-C),\qquad bCA=b(1-C^2)/2.                 \tag{1}
\]
Evaluate either side on an actual \(\Phi_t\), \(|t|\le4\). Unary attachment
on the left multiplies the tree factorial by \(|t|+1\), and the right
sides have the same values by the paid moments. Let \(l,p\) be the last and
penultimate raw indices with nonzero weights. Column \(l\) of the first
identity forces \(c_l=1\). In column \(p\), the two left sides agree
(the only live contributing row is \(l\)), so
\(b_p(1-c_p)^2/2=0\). Thus **the final two live raw clocks are both 1**.

We may first merge literal identical rows recursively and keep at most
six coordinates. Such a fold contracts the incoming coefficients and adds
the two output weights. It preserves the entire rooted recursion and all
leaf tests, since the two stages have the same clock. Call the remaining
rows raw rows, indexed from 1. Then \(c_1=0\),
\(a=c_2\ne0\), \(e_2=-a^2/2\) and \(g_2=0\). A row of clock 0 or \(a\)
in position 3 with \(A_{32}=0\) is a literal duplicate, so is not present.
Whenever raw 3 has a nonzero clock \(x\) and is quadratically honest,
\(A_{32}=x^2/(2a)\) and \(g_3=-a x^2/4\ne0\).

## Clock groups

Let \(m\) count the distinct nonzero clocks with at least one nonzero
raw weight. A group is effective if its sum of weights, denoted \(B_x\),
is nonzero. At least three nonzero groups are effective: otherwise the
polynomial \(X\prod_{x\ne0,\,B_x\ne0}(X-x)^2\) has degree at most five,
vanishes on effective sites, but has strictly positive integral.
Thus \(3\le m\le5\).

**Five distinct live clocks in raw positions \(\ge2\).** This includes
\(m=5\) and also \(m=4\) with an additional live raw clock zero. Call the
five distinct nodes \(x_i\), and let \(H(X)=\prod_i(X-x_i)\). The four
first-defect moments give \(b_i e_i=\kappa/H'(x_i)\); raw 1 contributes
zero since \(e_1=0\). Because raw 2 is live, \(\kappa\ne0\). Interpolate
the five \(e_i\) by \(E(X)\) of degree at most four. The two second-defect
moments give \(\sum_i E(x_i)/H'(x_i)=\sum_i x_i E(x_i)/H'(x_i)=0\).
Comparison of the top interpolation coefficients yields
\(\deg E\le2\). The other paid moments, with \(j=1,2,3\), now imply
\(\int_0^1 X E(X)^2\,dX=0\): evaluate by scalar exactness, and
the factor \(X\) kills any discrepancy between \(E(0)\) and raw row 1.
This contradicts \(E(a)=e_2\ne0\).

**Four nonzero labels.** Apart from the preceding case, there are four
live distinct nonzero raw clocks, with at most one extra raw position
after row 1. With no repeated live nonzero clock the first-defect moments
give \(e_i=0\) at each live nonzero raw row. Hence raw 2 is dead, and the
four nonzero live raw rows are exactly 3 through 6. On all other indices
\(e=0\), so \(e\) is independent of the cubics in the clocks (it is zero
on five distinct clock labels counting raw 1). If \(g=P(c)+k e\) for
a cubic \(P\), then \(P(0)=0\) and the paid \(bC^j g=0\) for \(j\le2\)
give \(\int_0^1 X^j P(X)=0\). Writing \(P=XQ\), \(\deg Q\le2\), shows
\(\int_0^1 XQ^2=0\), hence \(P=0\); this contradicts \(g_3\ne0\).
So \(1,c,c^2,c^3,e,g\) have rank six. Equation (1) contradicts distinct
last two nonzero live clocks.

With a repeated live nonzero clock, all of 2 through 6 are live and
these are one pair and three singletons. The four first-defect moments
kill each grouped first defect. The two second-defect moments then kill
the grouped square of the pair (singletons have \(e=0\)). On any pair
of live raw weights these two identities give individually zero defects
if the group weight is nonzero. If its weight is zero they give equal
defects. Thus raw 2 must be a member of a cancelling pair at \(a\), both
with the same nonzero \(e\); all singletons have zero \(e\). Raw 3
cannot be the other member: \(c_3=a\) and \(e_3=e_2\) would imply
\(A_{32}=0\), a literal duplicate. Therefore \(g_3\ne0\) at a singleton.
If \(g\) were equal at the pair, its grouped mass there would be zero,
and its three moments would force zero at the three singletons. Thus
\(g\) distinguishes the pair. The pure cubics have rank four, \(e\)
is independent of them (it vanishes at four other distinct labels),
and \(g\) is independent of their span with \(e\) because it
distinguishes the pair. Equation (1) again contradicts the placement:
there is only one repeated live pair and it contains raw 2.

**Three nonzero labels.** All three group weights \(B_x\) are nonzero.
There are at most four clock groups including zero, so the four
first-defect moments kill every grouped first defect. A singleton
nonzero raw weight at a clock has \(e=0\); when an additional live zero
clock is paired only with raw 1, it likewise has \(e=0\). Any surviving
grouped squared defect is therefore supported on at most two labels,
by the total raw count. The two square moments kill these grouped
values. At a nonzero live pair this implies both defects individually
zero, since \(B_x\ne0\).

If raw 2 is live, it must consequently be in a triple of weights at
\(a\). The other two nonzero labels are singletons, so raw 2 through
6 are all live, and there is no extra raw zero. The grouped moments
of \(g\) force \(g=0\) on the singletons and zero group mass at \(a\).
Raw 3 cannot be a singleton, since it would be quadratically honest
and have \(g_3\ne0\). Thus \(c_3=a\), \(A_{32}\ne0\) by absence of a
duplicate, \(g_3\ne0\), and \(e_3\ne e_2\). Cubics have rank four
on the labels \(0\) and the three nonzero labels, and \(e\) is
independent of them by its contrast at \(a\). If \(g=P(c)+ke\),
its group identities and the nonzero group masses imply \(P=0\)
on all three nonzero labels; raw 1 gives \(P(0)=0\). Hence \(g=ke\),
contradicting \(g_2=0,\ e_2\ne0,\ g_3\ne0\). Rank six forces
(1), but the only repeated nonzero clock already occupies both
earliest positions 2 and 3 and only one further position. It cannot
occur at both of the last two live positions.

If raw 2 is dead, there are still at least three live nonzero raw
positions among 3 through 6. There are only the following alternatives.

* Four such positions. There is one pair, all live \(e\) are zero, and
  \(e\) is supported at raw 2. Thus \(g_3\ne0\). The three group
  moments of \(g\) force the pair to contain raw 3 and to
  distinguish its members. The cubics, \(e\), and \(g\) have rank
  six (the cubics and \(e\) cannot distinguish that pair). This
  contradicts (1), since the only repeated nonzero clock already
  occurs at raw 3.
* Three such positions and one more live zero. Every live \(e=0\).
  Raw 3 cannot be the zero position because \(c_3=e_3=0\) would
  make it a literal origin. Hence \(g_3\ne0\). If the extra zero row
  had \(g=0\), the three nonzero group moments would force \(g_3=0\).
  So \(g\) distinguishes that row from raw 1. Again the cubics,
  \(e\), and \(g\) have rank six, inconsistent with (1) and the
  three distinct live nonzero labels.
* Three such positions and no additional live position beyond raw 1.
  On these nonzero rows \(e=f=g=0\) pointwise by the three group
  moments (origin has zero \(f,g\)). Raw 3 cannot be a nonzero
  live position because then \(g_3\ne0\). The three nonzero live
  rows are therefore exactly 4, 5, 6, with distinct clocks \(x,y,z\).
  This is the two-helper case below.

All arguments apply after a fold to fewer than six rows; the cases
requiring six distinct raw positions simply cannot then occur.

## Two dead early helpers

Rows 2 and 3 have output weight zero, not necessarily zero stage entries.
Let \(h=c_3\), \(\alpha=A_{32}\), \(q_i=A_{i3}\) at the three live
nonzero rows, and \(k=-e_3/e_2\). On these rows \(g_i=0\) and the only
possible defect \(e\) is at helpers 2 and 3. Thus \(A_{i2}=k q_i\).
Put \(\ell=ka+h\), \(M=ka^2+h^2\), \(N=ka^3+h^3\). At raw 4 the
true first and second primitive moments give
\[
 \ell q_4=x^2/2,\qquad M q_4=x^3/3.
\]
In particular \(\ell q_4\ne0\) and \(M=2x\ell/3\).

The two paid moments of \(Ag\) kill \(q\) if \(\alpha\ne0\):
on the live positions \(Ag=\alpha e_2 q\) because \(g\) vanishes
everywhere else except helper 3. If \(\alpha=0\), then \(h\notin\{0,a\}\)
(otherwise raw 3 duplicates an earlier row) and \(e_3=-h^2/2\).
The two paid moments of \(A(Ce)=(h-a)e_3 q\) now kill \(q\).
There is no contribution at raw 1 in either derivation.
Consequently \(q\) and \(u\) lie on the same one-dimensional space
annihilated by \(b,bC\) on the three live nonzero positions.

At raw 5 only clock \(x\) precedes it among the nonzero live rows.
Its true first and second primitive moments, with \(r=A_{54}\), read
\[
  \ell q_5+rx=y^2/2,\qquad M q_5+rx^2=y^3/3.
\]
Their difference gives \(\ell q_5=y^2(3x-2y)/(2x)\).
But proportionality of \(u\) with \(q\) compares the two actual
fourth-power residuals
\[
  u_4=Nq_4-x^4/4,\qquad u_5=Nq_5+rx^3-y^4/4 .
\]
It forces \(rx^3-y^4/4=-x^2\ell q_5/2\). Eliminating \(r,q_5\)
by the already-paid moments leaves
\[
             -y^2(y-x)^2=0 .
\]
This contradicts the distinct nonzero live clocks. The proof is complete.

## Replay

Run `python3 -B check.py` (Python 3 and SymPy), and
`sha256sum -c MANIFEST.sha256`. The script generates the actual rooted
tree templates independently, verifies every homogeneous consequence
and both reverse payouts on them, and checks the exact interpolation,
signed-pair and two-helper algebra. The clock-group exhaustion and
the real positivity steps are in the proof above. There are no
numerical fit, floating tolerance or external dependency tableaux.
