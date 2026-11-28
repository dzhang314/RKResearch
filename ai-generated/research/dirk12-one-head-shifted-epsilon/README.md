# Shifted one-head reverse cut with a paid reflected pair

This is an exact construction ingredient and a necessary
causal test, not a complete order-twelve tableau or a stage
bound. Work with the twelve-scalar-site, nine-old, two-copy
route, with eleven formal suffix rows and two literal merges.
The assumed old top error band is \(X(X-z)(X-u)P_{\le3}\),
where \(z,u\) are the two old grade-seven copies, at the first
two positions of the forward suffix (last in reverse).
Coefficients lie in \(S=\mathbb Z[1/12!]\).

## Shift all low actions, then keep the paid mixed top test

Use \(Y=1-X\), \(I(P)=\int_0^1P(X)\,dX\),
\(\mathbf W_j=\mathbf w\odot\mathbf y^j\), and a proper head
\(h\) with reverse time \(t=1-h\). The true reverse lower
triangular matrix is \(K\). Put
\[
 \boldsymbol\varepsilon=\boldsymbol\Delta+
    (\mathbf W_3-t^2\mathbf W_1)/6,
 \qquad \mathbf G=\mathbf W_3/6+\boldsymbol\Delta.
\]
The actual lower equations
\(K\boldsymbol\Delta=\mathbf y\odot\boldsymbol\Delta/4\),
\(K\mathbf W_1=\mathbf W_2/2\), and
\(K\mathbf W_3=\mathbf W_4/2+3\mathbf y\odot\boldsymbol\Delta/2\)
imply
\(K\boldsymbol\varepsilon=\mathbf y\odot\boldsymbol\varepsilon/2\).
Scalar quadrature through degree eleven and offset moments
through degree eight give the shifted moment rule
\[
 \sum_i x_i^j\varepsilon_i=-t^2 I(X^jY)/6,\qquad 1\le j\le8.
\]
This rule is not the original signed cubic \(\boldsymbol\Delta\)
rule. The first actual body has \(y_a=2t,\Delta_a=-w_a t^3\),
so it has \(\varepsilon_a=0\). The second-body branch
\(\Delta_b=w_b y_b(t^2-y_b^2)/6\) has \(\varepsilon_b=0\)
as well. This includes the zero-offset reflection \(y_b=-t\),
not arbitrary silent \(\Delta_b=0\). The terminal and first
proper head also have \(\varepsilon=0\). Thus seven true late
body coordinates remain. Their nodal polynomial \(H_7\)
must satisfy \(I(XY H_7)=0\) when \(t\ne0\); for seven distinct
real rational clocks it suffices, with the lower seven
moments paid using their cardinal basis. If the late set is
symmetric about \(1/2\), \(H_7\) is odd and the nodal moment is
automatically zero. This permits the second clock to move
without retuning the signed-moment compatibility.

For the top-band polynomial \(f\), the genuine mixed test
\(\langle\mathbf f,K(\mathbf x\odot\mathbf G)\rangle=0\) gives
\[
 \big\langle\mathbf f,K(\mathbf x\odot\boldsymbol\varepsilon)
  -\mathbf y\odot\mathbf x\odot\boldsymbol\varepsilon/2\big\rangle
  = -t^2 I(fY^3)/36 .
\]
Indeed \(\mathbf x\odot\boldsymbol\varepsilon=\mathbf x\odot
\mathbf G - t^2(\mathbf W_1-\mathbf W_2)/6\). Applying the
actual two lower power equations gives the first term
\(-t^2 I(fY^2)/12+t^2 I(fY^3)/18\); the signed shifted rule
makes the reference term \(-t^2 I(fXY^2)/12\). All powers are
paid: \(f\) has zero constant term and degree at most six,
and multiplying it by \(XY\) for the shifted moment has
degree at most eight. No order-thirteen test is used.

## The literal coefficient from the first live reverse body to the second

Let \(c\) **precede** \(d\) in reverse, and let them be the
first two \(\varepsilon\)-live ordinary unmerged late bodies.
The copied sites are later in reverse. Let \(C_5\) be the
monic polynomial on the other five late coordinates, including
both copy sites. The valid test \(f=XC_5\) vanishes on all of
them. For earlier \(\varepsilon\)-silent rows the shifted change
is zero by causality, and at the first live row it is zero by
\(K\boldsymbol\varepsilon=\mathbf y\odot\boldsymbol\varepsilon/2\).
At the actual second live row it is
\((c-d)\varepsilon_c K_{d,c}\), by subtracting \(d\) times
that row's low shifted equation. These two unmerged positions
survive redirection, so \(K_{d,c}\) itself must be paid.
The cardinal read gives
\[
 \varepsilon_c=-\frac{t^2 I(XY(X-d)C_5)}{6c(c-d)C_5(c)}.
\]
Combine the two equalities in \(\mathbb Q\), guarding the true
nonzero \(\varepsilon_c\), pair gaps and \(t\), to obtain
\[
 \boxed{
 K_{d,c}=\frac{c C_5(c) I(XY^3 C_5)}
               {6d C_5(d) I(XY(X-d)C_5)}.}
\]
This is a directed coefficient to the actual earlier ordinary
body, not the transposed forward tap or its reciprocal.

If the late seven are symmetric and \(d=1-c\), the other-five
polynomial is odd about \(1/2\), with \(C_5(d)=-C_5(c)\).
Consequently \(I(XY (X-d) C_5)=I(XY (X-1/2) C_5)\).
In \(Y^2\), only its odd term about \(1/2\) contributes,
so \(I(XY^3 C_5)=-I(XY (X-1/2) C_5)\). Thus the exact
required tap simplifies to **\(K_{d,c}=c/(6d)\)**, independent
of the other five late coordinates. For example the reflected
pair \(1/8,7/8\) has directed coefficient \(1/42\).
A nonreflected example on late \(\{1,2,3,6,9,10,11\}/12\)
has \(K_{1/6,1/12}=-5825/2184\), unpaid at 13; reversing
the actual order changes it to \(-466/75\), which is paid.
The independent exact replay verifies sixteen specific
varied symmetric late sets, with the shifted eight moments,
orientation and reflected simplification checked literally.

## Residue support, and the two actual old banks

At an outside prime where \(t\) is a unit, if all unmerged
\(\boldsymbol\varepsilon\)-live residue weights occupy at most
one label \(r\), then on all their causal columns
\(\mathbf x\odot\boldsymbol\varepsilon=r\boldsymbol\varepsilon\).
Together with the true low shifted equation this forces the
shifted top change to vanish on all unmerged rows. The band
polynomial kills the two copied rows, even if some other
clocks merge only in the residue. Thus at least two distinct
unmerged live residue labels are needed if one of the audited
right-side integrals is nonzero. This argument neither divides
by a residue weight nor assumes scalar output signs.
For \(f_0=X(X-z)(X-u)\) the two test moments are:
\[
\begin{array}{c|cc}
(z,u)&I(f_0Y^3)&I(X f_0Y^3)\\
(5/6,1/2)&29/5040&1/1008\\
(5/8,3/8)&59/26880&3/8960
\end{array}
\]
The numerator gcd is one in both rows and all denominators
are paid. They therefore suffice at every outside prime at
which \(t\) is nonzero in the residue. There is no claimed
support conclusion at an outside prime dividing \(t\).

The separate `compressed9-scaled-three-fourths.json` literal
comes from the published old matrix multiplied by \(3/4\),
and degree-\(j\) decoder row multiplied by \((4/3)^j\).
Its actual matrix and degree-five decoder denominators are
\(53648179200\) and \(31185\). The Python exact replay
verifies 85 actual rooted vectors in the scaled matrix,
all 37 complete dense reads, monomial left inverse and both
causal coefficient row equalities \(A_7=J_{5/8}D\),
\(A_8=J_{3/8}D\). The two final ports are genuinely pure
through seven, the grade-seven top error band has rank four,
and all denominators are paid. An earlier stage also happens
to have clock \(3/8\); the physical copy at index 8, not that
other stage, supplies the stated integrated decoder row.
This is still an old block and does not pay the later suffix.

## All-height last early clock, with fixed head and first body

Fix the late seven and \(h,a=2h-1\), in addition to scalar
anchors \(0,1\). Write \(F\) for the eleven fixed sites and
\(\mu=I(\prod_{q\in F}(X-q))\). The literal scalar weight of the
free second clock \(b\) is \(w_b=\mu/\prod_{q\in F}(b-q)\).
When \(\mu\ne0\), the product of unpaid parts of the primitive
integer gap forms for \(b\) divides the unpaid part of the
numerator of \(\mu\). This does not assume fixed or moving
gaps are units. The denominator form and the eleven primitive
gap forms have pairwise nonzero integer determinants.
Precisely, the gcd of any two evaluated forms at a reduced
numerator/denominator divides their pair determinant. For each
paid prime at most one form exceeds the largest paid valuation
of its pair determinants. Among any seven chosen forms at
least two therefore divide their full finite bounds. The
signed-divisor enumeration over all eligible pairs exhausts
possible \(b\), solving the two integer forms by Cramer and
checking all remaining forms and the actual weights. A zero
\(\mu\) gives a separate silent moving score, not a positive
seed in the nonzero-weight census.

For the six checked width-eighth late banks with a broader
fixed/head rational probe, 766 qualified heads have 1770
individual all-height \(b\) candidates; 146 have a completely
paid scalar rule, and one pays the actual first-body gates.
That sole seed is the separately identified near case with
second strict tap \(35/208\), unpaid at 13. Ten width-twelfth
late banks and 211 qualified heads give 1345 individual
all-height candidates and 136 paid scalar rules, none with a
paid actual first body. Six silent-moving-score fibres in the
second family are outside this concrete first-weight probe.
Neither fixed/head set is a complete search over \(h\), so
no general symmetric-late impossibility is asserted.

Run `verify-shifted-early.py` and `verify-scaled-bank.py`
for the literal arithmetic. `symmetric-late.py --m 8 --width
6 --height 28` and `--m 12 --width 10` replay the two censuses
with SymPy available for divisor factors. The Lean module
checks the generic cleared shifted low, mixed top, directed
row and reflected-pair arithmetic on all four releases. The
true rooted-stage and modulus-to-chronology arguments above
are mathematical; there is no claimed full native order-12
result for the incomplete suffix.
