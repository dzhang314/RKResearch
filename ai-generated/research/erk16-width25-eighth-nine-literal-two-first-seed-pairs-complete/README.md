# The literal-terminal four-site two-first-seed-label chart is impossible

Let \(K\) be a field with \(16!\ne0\), and let an original
strictly explicit 25-stage Runge–Kutta tableau have ordinary
rooted order sixteen. Write \(F_j,E_j,f_j\) in rooted grade
\(j\) (size minus one), \(c=A\mathbf1,\ y=1-c,\ N=A^{\mathsf T}\),
and \(s=Nb-yb\).
Assume \(f_8=9\), exactly two distinct numerical labels on
the original physical nonzero \(s_i\), and exactly four such
sites. Assume the **original physical terminal** \(t\) is
literal: \(e_t\in E_8\). Under these hypotheses there is no
tableau. This is an all-paid-field exclusion of only this
literal four-site chart; it makes no claim for the nonliteral
terminal or for five or six original first-seed sites.

## 1. The exact crop and the actual quartic fit

The [two-label census](../erk16-width25-eighth-nine-two-first-seed-labels-physical-census/README.md)
gives two actual opposite-signed pairs and
\(h=Ns_a\) supported strictly before their finishers.
Use the [double crop](../erk16-width25-eighth-nine-two-first-seed-double-crop/README.md)
\(B=\Pi AR,\ \beta=R^{\mathsf T}b\) keeping the true physical
origin \(o\). Here \(R\) copies each deleted later partner
from its earlier same-clock mate. The crop need not have
ordinary order sixteen. Its actual rooted vectors through
size fourteen are the old restrictions, with original
weighted tests through higher sizes used only as in the
[low-fit lemma](../erk16-width25-eighth-nine-two-first-seed-double-crop-low-fits/README.md).

The literal terminal gives \(b_t\ne0,\ y_t=0,\ s_t=0\);
it survives the crop and has \(\beta_t=b_t\ne0\).
The [terminal-debited count](../erk16-width25-eighth-nine-two-first-seed-pairs-late-suffix/README.md)
gives genuine \((f_5,f_6,f_7)=(5,6,7)\) and at least eight
different numerical \(h\)-components. The
[flat repeat exclusion](../erk16-width25-eighth-nine-two-first-seed-double-crop-repeat-exit/README.md)
therefore rules out the case in which every signed
numerical \(h\)-pool vanishes. The row \(h\) kills clock
powers through degree twelve. If any of its numerical
pools is nonzero, there must be at least fourteen nonzero
pools by degree-twelve interpolation on those nonzero
pools. Consequently \(m\coloneqq|\{i:h_i\ne0\}|\ge14\).

On the crop put \(I=\{i:h_i\ne0\}\) and
\(H=\operatorname{span}\{e_i:i\ne o,\ h_i=\beta_i=0\}\).
The flat result gives \(f_4=4\), a nonzero fit of rank one,
and an actual \(w\in F_4\) realizing
\[
                    h w=h Q(y),\qquad
                \beta w=h P(y),\qquad
                 \deg Q\le4,\quad\deg P\le1,\quad Q\ne0.
\]
The fit kernel \(F_4\cap H\) has dimension three.
The exact pure mark identities from \(F_4\) through \(F_7\)
imply that every \(F_7\)-column vanishes at every off-\(I\)
site with \(\beta_i\ne0\): this holds in \(F_4\) by the
ordinary weighted fit and is preserved by all marks.

## 2. Five actual contrast sites are forced

Define \(V_0=\beta Q(y)-hP(y)\), \(V=Y V_0\). The true
support of \(V\) is off \(I\), off \(H\), and off the
literal terminal \(t\). Each supported site has
\(\beta_i y_i Q(y_i)\ne0\). For every polynomial \(M\),
the genuine reverse and global identities from the low-fit
lemma are
\[
\begin{aligned}
 (B^{\mathsf T}(M(y)V))_i
   &=\beta_i\int_0^{y_i} X M(X)Q(X)\,dX
        &&(i\notin I,\ \deg(XMQ)\le6,\ \deg(XMP)\le3),\\
 \sum_i M(y_i)V_i
   &=\int_0^1 X M(X)Q(X)\,dX
        &&(\deg(XMQ)\le15,\ \deg(XMP)\le12).
\end{aligned}
\]
The polynomials \(XMP\) in the two lines have deliberately
different budgets.

If \(V\) has at most three distinct numerical labels, let
\(Z\) be their monic hull. Take \(M=Z X^k\) for
\(0\le k\le \deg(ZQ)\le7\). The global budgets hold since
\(1+3+7+4=15\) and \(1+3+7+1=12\).
The \(X\)-weighted Cauchy Gram through degree seven is a
paid unit (maximum denominator sixteen), contradicting
the nonzero polynomial \(ZQ\).

If it has exactly four different labels, take their monic
quartic \(Z\). Its seven global tests \(M=Z X^k\), \(0\le k\le6\)
are again paid, with bounds \(15,12\). At the physically
latest contrast site \(i\) with label \(a\), the true reverse
tests \(M=1,X\) stop unconditionally. At the physically latest
contrast site with label \(r\ne a\), the test \(M=X-a\) kills
all later contrast donors, including any repeats of label \(a\).
Both chosen weights are nonzero and \(a,r\ne0,\ Q(a)\ne0\).
The reverse degrees are at most \(6,3\).
For \(\deg Q\le3\) this is the
[paid weak-four low-degree obstruction](../erk16-paid-low-degree-weak-ports/README.md);
for degree four it is the
[paid weak-four second-stop obstruction](../erk16-paid-weak-four-quartic-second-stop/README.md).
Thus \(V\) has at least five different labels.

The disjoint **physical** count on the crop is now
\[
                     23\ge m+\dim H+|\operatorname{supp}V|+1
                         \ge14+3+5+1=23.
\]
Equality proves \(m=14,\ \dim H=3\), exactly five contrast
sites with distinct nonzero labels, and no other site except
\(I\), the three blind sites, and the actual terminal.
In particular all fourteen nonzero \(h\)-pools must be
physical singletons. Also \(F_4\cap H=H\) literally.
The physical origin \(o\) is either in \(I\) or is a
contrast site; it is neither a blind axis by definition
nor the physical terminal.

## 3. The true forward mask at either origin

Use the forward polynomial \(q(X)=Q(1-X)\), and let \(g\)
be the restriction of \(q(c)-w\) to the three blind axes,
extended by zero. Then \(g\in H\subset F_4\), and
\[
                           \theta=q(c)-w-g
\]
is supported only at the five actual contrast sites and
possibly the physical terminal. Indeed the true \(h\)-fit
cancels every \(I\)-site individually. For every
\(\deg M\le2\) the genuine forward primitive law gives
\[
          B(M(c)\theta)
                  -\left(\int_0^{c_i} M(X)q(X)\,dX\right)_i
                        \in F_{5+\deg M}\subset F_7 .
                                                               \tag{1}
\]
This uses \(w+g\in F_4\), the paid marks and unary advance,
and the true polynomial primitive of the same degree. The
pure correction vanishes at each actual contrast site by
the exact \(F_7\)-vanishing above. The terminal cannot be
an earlier donor for any of these reads.

If \(o\in I\), its pure value is zero, so \(Q(1)=q(0)=0\).
No contrast can have \(y=1\), since there its putative
\(V_i=y_i\beta_i Q(y_i)\) would be zero. Take the first two
contrast sites in physical order, at distinct nonzero forward
clocks \(u,a\). At the first use \(M=1,X,X^2\) in (1);
there is no earlier supported donor. At the second use
\(M=X-u,X(X-u)\), which suppress the earlier contrast.
Dividing \(q(X)=X\bar q(X)\) as a polynomial produces a
nonzero \(\bar q\) of degree at most three; no nonzero clock
is assumed positive. The stopped primitives are exactly
the three first and two second tests of the
[paid cubic gate](../erk16-paid-physical-weak-ingress/README.md#4-the-cubic-gate-and-the-remaining-forward-replacements)
for \(\bar q\), contradiction.

If \(o\) is contrast, its label is \(y_o=1\). The four other
contrast sites in strict physical order have distinct forward
clocks \(u,a,k,z\), all outside \(\{0,1\}\).
Their values of \(q\) are nonzero. At the first proper site
\(u\), use \(M=X,X^2\) in (1), killing the origin, to earn
\[
                \int_0^u Xq=\int_0^u X^2q=0 .
\]
At the next proper site \(a\), use \(M=X(X-u)\), killing
both the original origin and the earlier proper contrast.
This gives the actual exceptional inner forward test
\(\int_0^a X(X-u)q=0\).

In the reverse direction, the true last contrast has label
\(1-z\). Multipliers \(M=1,Y\) at that site yield the
two outer reverse tests, which reflect into
\(\int_z^1 (1-X)q=\int_z^1 (1-X)^2q=0\).
At the penultimate contrast \(k\), the only later contrast
donor is \(z\); the multiplier \(M=Y-(1-z)\)
gives exactly the exceptional inner reverse test
\(\int_k^1 (1-X)(z-X)q=0\).
The two reverse budgets are still at most \(6,3\),
and the node \(t\) is omitted only because its true
reflected weight in \(V\) is zero.

Finally take \(Z=\prod_{\xi=u,a,k,z}(Y-(1-\xi))\), the
quartic hull of the proper reflected contrast labels.
The six actual global tests with
\(M=(1-Y)Z Y^j,\ 0\le j\le5\), kill all five contrast
sites. The exact highest degrees are at most
\(1+1+4+5+4=15\) on the ordinary side and
\(1+1+4+5+1=12\) on the \(h\)-side.
Reflecting gives the weight \(X(1-X)\) and all scalar
polynomials of degree at most five, with the actual
forward hull \((X-u)(X-a)(X-k)(X-z)\).

These are the complete paid weak-five tests. For
\(\deg q\le2\) use the
[low-degree exit](../erk16-paid-low-degree-weak-ports/README.md).
For degree three use the
[opposite-end cubic exit](../erk16-paid-weak-five-cubic-reflected-exit/README.md).
For degree four use the
[projection cutoff](../erk16-paid-weak-five-quartic-projection/README.md)
and the
[unit ideal on its parameter hull](../erk16-paid-weak-five-quartic-parameter-hull/README.md);
at the three residual primes use the
[actual inner tests](../erk16-paid-weak-five-quartic-exceptional-primes/README.md),
both earned above. The actual two outer labels are nonzero
and nonunit in their respective anchored coordinates, and
their \(q\)-values are nonzero by contrast, so every scalar
guard is satisfied. This contradicts the origin-contrast
case, completing the literal four-site exclusion.
