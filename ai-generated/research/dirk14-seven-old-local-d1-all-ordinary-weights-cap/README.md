# Complete weight-pattern obstruction in the strict proper local-D₁ fold

A real 20-stage DIRK of ordinary order fourteen cannot be made in the
following **specified fold**: seven literal old rows with their degree-four
decoder, two first raw zero helpers, the actual three restores, an early
live proper co-site member, nine strictly proper ordinary physical rows,
and the opposite weighted terminal co-site at the same clock. All ordinary
labels are distinct from that special co-site. The original blocks are
\(A_{\rm new,new}=N\) lower triangular and
\(A_{\rm new,old}=JD-NED\). Assume actual \(D_0=0\) and actual
\(d=D_1\) localized on the special pair, \(d_i=w_i x^2/2\)
at reverse clock \(x=1-c\), zero elsewhere. The signed scalar rule
is through degree 13, with old scalar mass only at its endpoints.

There is **no** additional restriction on the nine physical ordinary
weights, including individual zeros, signed weights, or equal-label
groups of zero pooled mass. The result does not permit an ordinary
endpoint/novel co-site collision, different old bank, extra or
relocated helpers, or a nonlocal \(D_1\). It is not an unrestricted
real DIRK width lower bound.

## Original weights, moment budget, and the last live column

Use \(X=1-c,\ U=2X-1,\ u=2x-1,\ B(U)=U^2-1\),
\(I=\frac12\int_{-1}^1\), and \(h=N^\top d,\ g=N^\top h\).
For raw \(D_j=N^\top(wX^j)-wX^{j+1}/(j+1)\) the actual
old/new lift is \((-(ED)^\top D_j,D_j)\).
The original \(p\)-leaf and integrated comparisons give
\(D_p\perp Z_{13-p}\) for \(1\le p\le6\) by expanding
\(c^p=(1-X)^p\); unary descent gives \(h\perp Z_{11}\)
and \(g\perp Z_{10}\).
The true \(Z_7=\operatorname{ev}(BP_4)+\) two raw helper
units of the [literal old fold](../dirk14-seven-old-repeated-proper-donor/README.md)
is independent of weights, and stays valid on these distinct
proper evaluations. Larger actual bushes give the same
[original pooled budgets](../dirk14-seven-old-live-multiplicity-dispatch/README.md):
\(h,D_2\) kill evaluated \(BP_8\); \(g,D_3\) kill evaluated
\(BP_7\); \(D_4\) kills evaluated \(BP_6\).
All these vectors kill both original helper units.

Call an ordinary physical row **live** if its actual \(w_i\ne0\),
and call a label **effective** if its pooled scalar weight is
nonzero. There are at least six effective proper ordinary sites:
otherwise the square test \((1-U^2)Q^2\), where \(Q\) is their
monic hull, has positive integral and zero scalar quadrature
in degree at most twelve. Let \(m\) count *all* distinct ordinary
labels, including zeros. Their \(m+1\) distinct proper labels
including the original co-site govern the marked Vandermonde
dimension. Thus \(h,D_2\) are vertical for \(m\le8\)
(their pooled values and singleton entries vanish), \(g,D_3\)
are vertical for \(m\le7\) and have a single common pooled
cofactor dimension for \(m=8\), and \(D_4\) is vertical for \(m=6\).

At the **last live ordinary physical** column \(y\), every
later ordinary row has weight zero, even if its \(N\) row
is not zero. Earlier ordinary rows and early co-site cannot
tap that column. Only the row at \(y\) itself and the final
co-site appear in its two true \(D_0,d\) weighted equations.
They give
\[
          h_y=d_fN_{fy}=-x^2w_y y_X^2/[4(x-y_X)]\ne0,
\]
where \(y_X\) is the reverse clock at that physical column.
Here \(d_f\ne0\), \(w_y\ne0\) by choice, and
\(0<y_X<1,\ y_X\ne x\). Trailing zero rows are still present
in \(N\); no deletion or ordering of \(X\) by numerical size
is used. For every ordinary column \(j\), \(h_j=d_fN_{fj}\).
Consequently a singleton with zero \(h\) has zero terminal
tap, and for any vertical group the sum of terminal weighted
taps cancels. Summing all its true \(D_0,\ldots,D_p\) columns
and dividing only by a live **pooled** \(w\) yields ordinary
degree-\(p\) quadrature at its clock, on the distinct weighted
receivers actually available. A zero row can make no
weighted-moment contribution, but it may contribute to
\(g=N^\top h\) in a repeated group; those contributions are
accounted for below.

## Six and seven distinct ordinary labels

For \(m=6\) every pooled scalar label is live, even if some
of its constituent physical weights are zero. The
[156-case Lobatto proof](../dirk14-seven-old-six-live-labels-lobatto-cap/README.md)
depends only on these live pools. Its monic \(U\) hull is
\((429U^6-495U^4+135U^2-5)/429\), by the six exact
orthogonality moments for weight \(1-U^2\). In the latest
first **physical** appearance, include all copies of that
label (including zero-weight columns); by \(h,D_0,\ldots,D_4\)
pooled zero the combined support must integrate degree four
at that endpoint on itself and at most three other labels.
A label reachable there whose first physical occurrence was
earlier consumes one of the three extra copies, independent of
whether that later copy carries weight. The exact 156 separating
intervals therefore still apply; no additional supports arise.

For \(m=7\) the multiplicity pattern is one triple or two
pairs. A live singleton exists, since at least six labels are
effective. For the triple pattern the latest **live** singleton
\(a>0\) can see only itself and the repeated label \(Y\) in
weighted moments. Any following singleton is a zero-weight
row and \(h_a=0\) removes the terminal tap. True \(D_0,\ldots,D_3\)
force degree-three precision, impossible for the vanishing support
polynomial \((T-a)(T-Y)^2\) with strictly negative integral.

For two pairs \(Y,Z\), let \(a,b\) be the latest and second-latest
**live singleton** ordinary positions. Both exist, since at
least four of the effective ordinary labels are singleton.
The column at \(a\) has degree-three precision and no terminal
tap, so by the same sign test it needs a nonzero-weight
receiver of **each pair** after \(a\). In particular a pair
with two physical zeros is impossible. For each live-pooled
pair, its earlier physical copy must precede \(b\):
* If it followed \(a\), its two combined columns would see
  at most \(Y,Z\) in weighted support and need degree-three
  precision at its own endpoint, impossible.
* If it lay between \(b,a\), combining that live pair would
  need degree-three precision on \(\{a,Y,Z\}\) at the pair
  endpoint (say \(Y\)), while \(a\) needs it at endpoint \(a\).
  The cubic support identities differ by
  \((a-Y)(a+Y-8Z)\); substituting \(a+Y=8Z\) leaves
  \(3(a-Y)^2/4\ne0\). This excludes the intermediate position.
These checks use all actual group columns and only the live
pooled divisor, so they allow zero physical weight on an
earlier copy.

For a zero-pooled pair, both physical weights must now be
nonzero and opposite. Since \(h\) is also vertical, both
copies have exactly the same normalized \(h_i/w_i\);
all their accessible actual weighted taps can be summed in
the \(g\) read. A live-pooled pair has only its later copy
available to \(a,b\), and that row is live by the preceding
support necessity. A later zero-weight **singleton** may
sit anywhere but has \(h=0\), so contributes neither to the
moment nor to the true \(g\) read. At \(a,b\) the actual
two marked reads now use the same nonzero vector
\((H_Y,H_Z)\) of these two normalized marker values:
the last live ordinary column belongs to a repeated group.
The true \(g_a=g_b=0\) would force a singular two-column
matrix of exact cardinal integrals for the supports
\(\{a,Y,Z\}\), \(\{b,a,Y,Z\}\).
The [immutable determinant](../dirk14-seven-old-two-live-repeats-order14-cap/README.md)
has cleared numerator
\((Y-Z)[3(a-b)^3+(b-3a)A]\), with
\(A=a^2-2a(Y+Z)+6YZ=0\) by cubic support at \(a\).
All sites are distinct, so this is nonzero even if an
individual cardinal tap vanishes. Thus both repeat-pair
patterns are excluded with arbitrary physical weights.

## Eight distinct labels: one pair

Let \(y\) be the sole repeated label. Let \(z,a\) be the latest
and second-latest live singleton ordinary columns. The true
\(D_0,d,D_2\) and no terminal tap at \(z\) need a live copy
of \(y\) after \(z\): otherwise the support single node \(z\)
fails already in degree one. Thus the last live ordinary is
at \(y\), and \(z=3y\) by the quadratic support integral
\(\int_0^z (T-z)(T-y)\,dT=z^2(3y-z)/6\).

If the pool at \(y\) is live, its earlier physical copy
cannot follow \(z\), because the two combined \(y\) columns
would have only that label in weighted support, impossible
in degree one. Nor can it lie between \(a,z\): the combined
columns would integrate through degree two on \(\{y,z\}\)
at endpoint \(y\), forcing \(y=3z\) against \(z=3y\).
So the earlier copy precedes \(a\); the later \(y\) row is
live and is the only marked ordinary row that can tap
\(a,z\). If instead \(y\) is zero-pooled, the two weights
must be nonzero opposite by the live support at \(z\).
Their common \(h_i/w_i\) allows both accessible taps to
be summed in the \(g\) read. In either case other trailing
zero-weight singletons have \(h=0\) and cause no changes.

Thus with the one live normalized marker at \(y\), the
true \(g/w\) reads are that marker times the definite
\(y\) cardinal taps on distinct weighted supports
\(\{z,y\}\), \(\{a,z,y\}\).
Since \(g,D_3\) lie in a common one-dimensional **pooled**
cofactor space and \(g_z\ne0\), their singleton components
must be proportional. The
[exact three-column factor](../dirk14-seven-old-repeated-proper-order14-tail-cap/README.md)
is \(3a^2y(3y-a)^3/[16(y-a)]\ne0\) for this test,
because \(a\ne y,z=3y\). Hence the contradiction with
any number of zero ordinary singleton weights.

## Nine distinct labels: zero-weight rows included in interpolation

Here the [four exact padded adjoints](../dirk14-seven-old-repeat-free-four-pad-cap/README.md)
still give \(N^\top(p(U)h)\perp Z_7\) for every \(p\in P_3\).
Write \(H=B\prod_{\rm ordinary}(U-y)\), and put
\(\kappa(y)=w_yH'(y)\) at its scalar sites, extended as the
usual cardinal numerator. On the ten proper new labels
including \(u\), \(h\) has a constant pooled cofactor \(C\).
The last-live guard proves \(C\ne0\).
Thus at every ordinary site, even zero weight,
\(h_y=C/((y-u)H'(y))\).

If \(k\) ordinary rows have weight zero, \(k\le3\).
Choose nonzero \(p\in P_3\) vanishing at those \(k\) labels
and such that \(p/((U-u)\kappa)\) at the other \(9-k\)
ordinary labels interpolates in a polynomial \(M\in P_6\).
The \(k\) zero constraints and at most \(\max(0,2-k)\)
extra interpolation constraints are at most three
homogeneous linear equations on four coefficients. The
interpolant is nonzero since \(p\) cannot vanish at the
six or more live proper sites. At a zero row the actual
marked output coefficient \(p(y)h_y=0\), without dividing
by its weight.

For every \(q\in B(U)(U-u)P_3\) with the helper coordinates
zero, both special co-site outputs vanish: early by
actual causality, final by \(h^\top q=d^\top Nq=0\).
The same seven true \(D_0,\ldots,D_6\) moments and integration
by parts as in the four-pad proof give \(\sum w_i M(U_i)
(Nq)_i=I(MJq)\), where \(Jq(U)=\frac12\int_U^1q\).
The true \(p h\) adjoint read gives \(I(MJq)=0\).

Apply the top Lagrange coefficient on the twelve distinct
sites of \((U-u)H\) to \(pJq\) of degree at most \(3+7=10\).
All zero-weight ordinary terms vanish by \(p(y)=0\);
the \(+1\) term vanishes by \(Jq(1)=0\).
The extra \(u\) term is now retained exactly:
\[
 0=I(MJq)
 =\left(w_{-1}M(-1)-\frac{p(-1)}{(-1-u)H'(-1)}\right)I(q)
                  -\frac{p(u)}{H(u)}Jq(u).
\]
Take \(q_0=B(U)(U-u)^2,\ q_1=Uq_0\). Their pairs of
integrals \((I(q_j),Jq_j(u))\) are independent: the
determinant equals \((1-u^2)^4/180>0\).
Equivalently, the strict weighted means of \(U\) on the two
open intervals split by \(u\) are separated (the common test
\(q_0\) is strictly negative off its roots). Thus \(p(u)=0\)
and the endpoint bracket is zero. Set \(p_1=p/(U-u)\ne0\).
Now \(\kappa M=p_1\) at all ten sites of \(Q_{10}=H/(U-1)\),
including the ordinary zeros and \(-1\) without a divisor there.
As before scalar exactness on \((1-U)M^2\) and the top
coefficient of \(p_1 M\) force its strictly positive integral
to be zero. This covers the repeat-free case with every
physical weight pattern.

These ranks exhaust \(6\le m\le9\). No causally active
zero-weight row is silently removed from the theorem.

## Replay

The Python 3/SymPy/python-flint audit independently checks
the exact positive two-integral determinant and the maximal
three-zero ordinary case of the full Lagrange identity.
The linked immutable packets give their own exact symbolic,
Lobatto and stock Lean receipts for the shared factors.

    sha256sum -c SHA256SUMS
    python3 -B replay.py | diff -u expected.txt -
