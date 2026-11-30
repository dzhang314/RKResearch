# Three paid terminal costs close the distinct-active cyclic ERK12 \((5,7)\) chart

**Result.** No real strict width-nineteen ordinary rooted
order-twelve tableau with \(f_5=5,f_6=7\) can have
nonzero \(\ell=bA-b(I-C)\), exact cyclic
\(W=\operatorname{Ann}(E_6)=\ell P_4\), and individually
distinct clocks among the physical \(\ell\)-active sites.
This completes the distinct-active chart, including the
last fourteen-active, genuine one-spill case. By the
[actual passive-peer normalization](../erk12-nineteen-five-pure-cyclic-repeat-ingress/README.md),
it also excludes the chart with all nonzero pooled
\(\ell\)-reads and genuine \(E_5\) agreement inside each
active fibre. Distinctness is not imposed on raw or
\(\ell\)-quiet rows. The real interval stays **19–21**.

The reusable ingredient is a **three-cost, four-site**
proper terminal obstruction for a truly weighted
one-slot bank. An aligned intermediate shifted row
is handled by one more genuine shift, not assumed
nonaligned.

## 1. The weighted three-cost obstruction

Let \(Y=I-C\), and let an actual row \(\beta\) be
weighted exact for the reflected density \(Y^m/m!\)
on the stages and low scalar tests, where \(m\ge0\).
Use ordinary-rooted grades (size minus one).
Here a right \(Y\) multiplies a scalar density
by \(Y\), and a right \(A\) takes its upper
primitive, in the reflected variable the
primitive from zero. A word of cost \(d\)
on \(\beta\) has nominal scalar density
\(\kappa\,Y^{m+d}/m!\) for its appropriate
constant \(\kappa\).
Set
\[
                         h=(m+1)\beta A-\beta Y .
\]
Suppose \(h\ne0\) and each genuine
zero-density word difference of cost \(d\le3\)
on \(\beta\) is in the actual row room
\(hP_{d-1}(Y)\). In the applications these
inclusions are derived from original
ordinary grades, not from a hypothetical
weighted tableau order at higher degrees.
The only scalar moment nonvanishings
needed below are \(\beta Y\mathbf1\ne0\) and
\(\beta Y^2\mathbf1\ne0\), and the true
\(hY\mathbf1=0\); all follow from the
actual low shifted tests.

Assume the final **four** physical stages have
different clocks and all are \(h\)-active.
Write \(N\) for \(A^{\mathsf T}\) in the reversed
physical order and \(y\) for the corresponding
reflected clocks; row expressions below are
viewed as the appropriate reversed columns.
Let \(t\) be the reflected clock at actual
terminal. There \(h=-\beta t\) by strictness,
so \(\beta,t\ne0\).
The true cost-three ledger gives globally
\[
 \begin{aligned}
 N\beta &= (\beta y+h)/(m+1),\\
 N(\beta y) &= \beta y^2/(m+2)+hR_1(y),\\
 N(\beta y^2)&=\beta y^3/(m+3)+hR_2(y),\\
 Nh&=hD_1(y),\qquad N(hy)=hD_2(y),
 \end{aligned}
\]
where \(R_i,D_i\) have degree at most \(i\).
For the last two identities \(h\) already costs
one, and \((hY^j)A\) has zero scalar density.

Both \(D_1,D_2\) have their full degrees.
If \(D_1\) loses degree, strictness at the
first reverse row gives \(D_1=0\), hence
the first-to-second reverse tap is zero.
There \(h=-\beta y\) on both first rows,
so those two distinct clocks are nonzero.
The \(N(\beta y)\) test makes
\(R_1(y)=y/(m+2)\) globally.
Thus for \(G=h+\beta y\),
\(NG=yG/(m+2)\).
If \(G\) is nonzero, its first nonzero
read has \(y=0\); earlier \(G\)-reads vanish.
On the first two measured clocks and on
this zero-clock row the degree-two remainder
\[
       N(yG)-y^2G/(m+3)
                        =h(D_2+R_2-y^2/(m+3))
\]
vanishes. Each read of \(h\) there is nonzero
(at the zero clock \(h=G\ne0\)).
The remainder polynomial is therefore zero.
Strictness forces \(yG=0\) globally, because
its first nonzero read would have nonzero clock.
The same conclusion holds directly if \(G=0\).
But its true sum is \(\beta Y^2\mathbf1\ne0\).

If \(D_2\) loses degree, \(N[h(y-t)]\)
is \(h\) times a polynomial of degree at most
one with two distinct first-row roots, hence
is zero. On the first three reverse rows
only the first can then be a nonzero donor
(the tap from second to third is zero).
Write \(a_i=\beta_i/h_i\) there.
The two true primitive identities give
\[
 a_i y_i=Z_0(y_i),\quad
 a_i y_i^2/(m+2)=Z_1(y_i),\quad
 Z_0=(m+1)a_1D_1-1,\quad Z_1=-D_1-R_1 .
\]
Both polynomials are affine. The three
distinct clocks force
\((m+2)Z_1=YZ_0\) identically, so \(Z_0\)
is constant and equals \(-1\) by terminal.
Thus \(G=h+\beta y=0\) on the first three.
Comparison of \(N(hy)=-N(\beta y^2)\)
there eliminates the same degree-two remainder.
It again forces \(yG=0\), impossible.
This proves both leading pivots with no
nonzero interior \(\beta_i\) requirement.

In original physical order let \(y_0,y_1,y_2,y_3=t\)
be the last four actual clocks. Let \(v=v_0\)
be the \(h\)-barycentric column on this four-site
suffix (zero elsewhere), and \(v_{i+1}=(Y-y_i)v_i\).
It has \(hP_2 v=0\). The three paid costs therefore
give every tested scalar word equality on \(v\).
The lower \(hY^j A\) marks give
\(A v_i=k_i v_{i+1}\) for \(i=0,1,2\):
strictness puts the next advance one site
later, and the actual \(h\)-polynomial
marks at the next smaller degree leave its
single barycentric line. In more detail,
\(A v_0\) kills \(hP_1\) on the last three
sites, \(A v_1\) kills \(hP_0\) on the last
two, and \(A v_2\) is literal terminal.
The leading \(D_2,D_1\) reads show
\(k_1,k_2\ne0\). If \(k_0=0\), the paid
\(\beta A^2Yv=(m+3)\beta A^3v\) would say
\(k_1k_2\beta v_3=0\), impossible.

Put \(z_i=A^i v\), \(\mu_i=\beta z_i\);
the terminal \(\mu_3\ne0\).
For \(D=AY-YA-A^2\), the scalar density is
zero. The paid \(\beta Dv,\beta ADv\)
place \(Dv\) on the unique common kernel line
in the last three physical slots, spanned by
\[
      u=z_1-q z_2+r z_3,\qquad
      q=\mu_2/\mu_3,\quad
      r=(\mu_2^2-\mu_1\mu_3)/\mu_3^2 .
\]
The coefficient of \(z_1\) in \(Dv\) is
\(y_0-y_1\ne0\) by the first strict read.
Thus the genuine third-cost
\(\beta Y Dv=0\) gives \(\beta Yu=0\).
The \(z_1,z_2\) terms are paid using
\(\beta Y z_i=(m+1)\beta A z_i\);
they cancel. Only \(r t\mu_3\) remains,
so \(r=0\) and \(\mu_2^2=\mu_1\mu_3\).

Now use \((Y-y_0)v=Av/k_0\) in the
two true positive tap words:
\[
 (m+3-k_0^{-1})\mu_3=y_0\mu_2,\qquad
 (m+2-k_0^{-1})\mu_2=y_0\mu_1 .
\]
Multiply by \(\mu_2,\mu_3\), respectively,
and subtract. It follows \(\mu_2=0\) and
then \(\mu_1=0\). Since the path coefficients
are nonzero, the two leading divided
differences \(\beta v_1,\beta v_2\)
are zero. Thus on the first three reverse
clocks the ratios \(\beta/h\) are constant
and equal to \(-1/t\).
Compare \(N(hy)=-t N(\beta y)\)
there using their actual predecessors.
The quadratic degree bound now gives
\(D_2+tR_1=y^2/(m+2)\) identically, hence
\[
                   N[y(h+t\beta)]
                           =y^2(h+t\beta)/(m+2).
\]
Strictness again forces the input to be
zero, since it vanishes wherever \(y=0\).
But its actual sum is
\(t\beta Y\mathbf1\ne0\).
This completes the four-site, three-cost
obstruction. The algebraic proof works with
the indicated genuinely paid denominators;
no sign is used in this terminal comparison.

For later uses, the same ledger gives a
three-site inlet fact. Suppose a literal
\(h\)-quiet stage \(i\) with
\(\beta_i\ne0,y_i=\rho\ne0\) has exactly
three successors, all \(h\)-active at
distinct clocks. \(hP_1 A e_i=0\)
and the true first primitive give \(Ae_i\)
a nonzero multiple of the three-site
barycentric \(w\). Its normalized
ordinary moments satisfy
\(\beta Y^n w/\beta w=(m+1)\rho^n/(m+n+1)\)
for \(n=0,1,2\), by the three actual
primitives at \(e_i\).
Also \(Aw=k(Y-s)w\) where \(s\) is the
first successor clock, by the lower
\(hA\) mark. The two genuine primitives
on \(w\) give
\[
 k\bigl(\rho(m+1)/(m+2)-s\bigr)=\rho/(m+2),\qquad
 k\bigl(\rho(m+2)/(m+3)-s\bigr)=\rho/(m+3).
\]
Their difference forces \(k=-1\), then
\(s=\rho\). Thus this quiet inlet requires
an actual same-clock successor.

## 2. Application to the last cyclic \((5,7)\) chart

The
[distinct-active reduction](../erk12-nineteen-five-pure-distinct-active-reduction/README.md)
leaves fourteen individually distinct active
clocks, four raw quiet axes physically 2–6,
and one literal living quiet unit \(j\) with
\(Ae_j=0\). All relevant rows have actual
\(L_d=\ell P_{d-1}\) for \(d\le5\).
In fact §1 with \(m=0,\beta=b,h=\ell\)
also forces \(j\ge16\): otherwise the
last four would all be active distinct.
The true \(\ell P_3 A e_j=0\) would then
itself prove \(Ae_j=0\) by the at most
three possible later distinct active sites.

Delete the inert \(j\) for the following
weighted outputs; this is **not** deletion
for the ordinary output \(b\).
Since its outgoing column is zero, all
rooted profiles restrict exactly on the
remaining strict eighteen-stage tableau.
The actual rows \(bY\) and \(bA=bY+\ell\)
are each exact for the first Beta density
\(Y\) through size eleven, by original
order and the single unary advance.
Both are zero at \(j\).
The last remaining physical stage \(k\)
is active. Choose \(\alpha\) so
\[
                    \beta_1=bY+\alpha\ell,\qquad
                    (\beta_1)_k=0.
\]
This genuinely weighted-exact row is now
supported on the first seventeen remaining
stages. Restrict to that strict prefix.
Coordinates of ordinary \(b\) itself are
not changed or interpreted as exact after
deleting \(j\).

The following degree transfer applies for
\(m=1,2\). An original row
\(\beta_m=bY^m/m!+\ell S\), \(\deg S\le m-1\),
has its zero-density word differences of
cost \(d\le3\) in the **original** \(L_{m+d}\):
the \(b\)-part has cost \(m+d\);
the \(\ell\)-part starts at cost at most
\(m\) and uses only \(d\) more marks or
advances. Thus these differences belong
to \(\ell P_{m+d-1}\) because \(m+d\le5\).
The actual original right-word states
vanish at \(j\), by initial weight zero,
\(Ae_j=0\), and pointwise clock marking.
If the selected \(\beta_m\) is supported
on a shortened prefix after also deleting
one or two of its latest active sites,
all right-word states are zero at these
sites, by strictness on the actual
eighteen-stage complement. Consequently
their corresponding distinct clock roots
factor in the polynomial for each
zero-density word difference, since the
discarded sites have \(\ell\ne0\).
For \(m\) such roots the resulting
word room on the retained coordinates
has shape
\[
                    \ell\prod_{a=1}^m(Y-y_a)P_{d-1}.
\]
All tested expressions are transported
actual words. This comparison does not
require that the ordinary \(b\)-tableau
left over is exact.

In particular the actual first residual
\(2\beta_1 A-\beta_1Y\) on seventeen
stages is either zero or a nonzero
multiple of the degree-one factored row.
If nonzero, §1 applies: the last four
are active at distinct original clocks,
and these remain active for the factored
row since the removed clock is different.
This is impossible.

If it is zero, it is also zero as an
original physical row, including the
already omitted \(j,k\) at which both
terms vanish. Thus
\[
           \beta_2=\beta_1 A=\beta_1 Y/2
                   =bY^2/2+\alpha\ell Y/2 .
\]
It is genuinely exact for \(Y^2/2\)
through size ten, by a single actual
unary advance of the first weighted row.
It vanishes at the last physical
coordinate of the seventeen-stage
prefix by strictness, whether or not
\(\beta_1\) was nonzero there. That
coordinate is another active original
site, so truncate to sixteen stages.
The above degree transfer now factors
both removed distinct active clocks.
If \(3\beta_2 A-\beta_2Y\ne0\),
the three-cost theorem applies to the
last four remaining distinct active
stages again, a contradiction.
If it is zero, the last nonzero
\(\beta_2\)-read must have \(Y=0\)
by strictness of its actual align
\(3\beta_2 A=\beta_2Y\).
But \(\beta_2=\beta_1Y/2\) vanishes
at every such site. The row cannot
be zero because it has the exact
nonzero second Beta constant moment.
This final contradiction closes
the distinct-active cyclic chart.
No effective weighted lower floor
or unearned fourth-cost propagation
was necessary for this exit.

[ThreeCostWeightedTail.lean](ThreeCostWeightedTail.lean)
checks the finite physical and paid word budgets
on stock Lean. The actual row, support and
rooted-order transfer proofs are written.
