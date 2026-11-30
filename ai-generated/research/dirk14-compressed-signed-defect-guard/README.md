# Signed low-defect guard for arbitrary suffix repairs of the compressed 21-to-20 tableau

Keep the **literal first eight forward rows** from the
[certified real 21-stage DIRK](../dirk14-twenty-one-restored/README.md).
After pooling its one equal-clock pair, keep its twelve late scalar
clocks. They are distinct and disjoint from the three old-copy clocks.
The twelve late clocks may be permuted. Output weights remain zero on
the five other old rows, and vary over the entire connected live
component of the degree-thirteen scalar rule containing the pooled
weights, not just the original weights.

**Fixed-weight obstruction.** No real causal suffix at the exact
pooled weights has ordinary order fourteen, even if every coefficient
in all twelve suffix rows, including every tap to the old block,
is changed.

**Uniform extension.** The same conclusion holds for every live
scalar weight vector on the connected slack sheet described below.
Every coefficient in the twelve suffix rows is again initially free.
No elementary profile of those rows is assumed fixed. In particular,
the proof does not assume that the old size-six restore survives or
that only the former forward edge is modified. Changing the old bank,
late clocks, old weight support, or crossing a scalar zero weight is
outside this result. This is not an unrestricted width-20 lower bound.

## 1. The exact live scalar component

Write \(X=1-c\) and \(P_j=\mathbb R[X]_{\le j}\). On the fifteen
distinct active scalar sites consider the monic hull \(\Omega\).
Write \(b_i^0\) for the certified original weights after pooling the
equal-clock pair; pooling leaves the scalar rule unchanged. By the
independent fourteen Vandermonde rows and leading coefficient of
cardinal interpolation, every scalar rule exact on \(P_{13}\) on
these sites is
\[
                   b_i(\delta)=b_i^0+\delta/\Omega'(X_i).
\]
The connected live component of \(\delta=0\) is
\((\delta_-,\delta_+)\), where the two nearest zeros of weights are
approximately \(-1.97707413577\cdot10^{-11}\) and
\(1.28823307963\cdot10^{-10}\), respectively. The replay strictly
orders these zeros relative to all thirteen others using the original
common real box. The respective late abscissae are denoted \(x_-\),
\(x_+\). In the original physical zero-based addressing, before
deleting row 19 and keeping its mass at row 17, they are rows 15 and 12.

No positivity of the discrete weights is used.

## 2. A necessary signed-square test forces genuine purity through six

For any rooted child \(u\) with \(m=|u|\le5\), let \(v_u\) be its
actual stage vector and \(\gamma_u\) its tree density. Put
\[
                 e=A v_u-c^m/\gamma_u .
\]
The three old weighted copies have \(e_i=0\) by their actual
scalar-through-seven profile identities, with no assumption on the
late rows.

At a true order-fourteen method, the trees \([u,\bullet^k]\) give
\(b^T c^k e=0\) for \(0\le k\le13-m\): subtract the exact scalar
quadrature. The actual trees \([u,u,\bullet^k]\) give
\(b^T c^k e^2=0\) for \(0\le k\le13-2m\), after subtracting the
scalar square and the cross term using the linear test at \(m+k\).
These are actual rooted trees; for example the second size is
\(1+2m+k\). Substituting the affine reflected clock gives the same
tests for all polynomials of the indicated degrees in \(X\).

Let \(L\) be the monic hull of the twelve late abscissae. Since
\(13-m\ge8\), the first tests give the actual parametrization
\[
                b_i e_i=p(X_i)/L'(X_i)\quad (i\text{ late}),\qquad
                p\in P_2.
\]
The leading-cardinal-coefficient formula gives one containment
because \(2+8<11\), and the independent nine Vandermonde tests on
twelve sites give equality of dimensions. All \(b_i\) in this
parametrization are live. Since \(13-2m\ge3\), necessarily
\[
                    \sum_{i\text{ late}}
                  \frac{q(X_i)p(X_i)^2}{b_i L'(X_i)^2}=0
                      \qquad(q\in P_3).                    \tag{1}
\]
At the exact pooled weights (\(\delta=0\)), the single fixed
multiplier \(q=X-1/32\) already suffices: the three leading
principal minors in basis \(1,X,X^2\) are strictly positive.
This is an independent fixed-data guard; it does not depend on
the uniform continuation.

For the extension, at \(\delta\le-1.95\cdot10^{-11}\), use
\(q=(X-1/32)(x_+-X)(X-x_-)\), and otherwise use
\(q=(X-1/32)(x_+-X)\). For either value the signed form in
(1) is positive definite on \(P_2\) on the relevant entire interval.
The replay extends the check to closed rational cover intervals
\([-1.98,-1.95]\cdot10^{-11}\) and
\([-1.95,12.89]\cdot10^{-11}\), respectively. Any omitted pivot
weight is not divided by in the Gram calculation: the multiplier
vanishes identically at that abscissa. All other Gram denominators
are guarded uniformly on the corresponding cover.

In basis \(1,X,X^2\), apply Cauchy--Binet to each leading principal
minor of the Gram matrix. The term at a subset \(I\) is its squared
Vandermonde times
\(\prod_{i\in I}q(X_i)/(b_i L'(X_i)^2)\).
Clear the common live denominator, of known sign, before interval
evaluation. The denominators are formed with the rescaled parameter
\(d=10^{11}\delta\); the discarded factors \(10^{11\lvert I\rvert}\)
are positive. After the exact affine substitution of each rational
interval to \([0,1]\), all three numerator polynomials have strictly
positive Bernstein coefficients. This proves Sylvester positivity
for every real \(\delta\) in the component. Because (1) now forces
\(p=0\), every such true late primitive is scalar. At a tree of size
at most six every child is in this range, so the actual late stage
profiles are scalar through size six, not just scalar-weighted.

## 3. The complete small deformation equation, with no assumed restore

Use the actual old degree-five decoder \(D\), clock evaluation \(E\)
at the late sites, and \(J_c f=\int_0^c f(t)\,dt\). Let
\(f_5(v)=[c^5]D(v_{\rm old})\) and
\(Z(v)=v_{\rm late}-E D(v_{\rm old})\). The eight independent
old features \(1,c,\ldots,c^5,h,ch\), with
\(h=A_{\rm old}c^2-c^3/3\), are checked on the exact old fixture.
The seven except \(c^5\) are in the old true span through size five
and the degree-five coefficient of their decoder is zero. Thus they
span its kernel. Scalar purity just proved means that any old tap
row differs from \(E J_cD-NED\) by a multiple of this one functional:
on each true old input through size five the desired primitive is
the polynomial primitive, and the actual late inputs on this tree
were just its scalar samples. Consequently the **entire** suffix has
the form
\[
 (Av)_{\rm late}=E J_cD(v_{\rm old})+N Z(v)+\kappa f_5(v),      \tag{2}
\]
with arbitrary real \(\kappa\) and arbitrary lower triangular \(N\)
in the selected forward late order. This is a forced normal form;
\(N\) is simply the actual late-to-late submatrix.

Let \(B_c=c(c-a)(c-b)\) be the three-copy hull, \(F=B_c^2\) and
\(\sigma=F'\). The true old decoder discrepancy of every size-six
child is a multiple of \(\sigma\), and this line really occurs.
Its newly allowed square/primitive defects in size seven are
generated by \(\kappa\) and \(N\sigma-F\), with scalar evaluations
understood. In fact for a child with scalar polynomial \(p\) and
\(D(v_{\rm old})=p-\lambda\sigma\), the new primitive error is
\[
       \kappa([c^5]p-\lambda[c^5]\sigma)+\lambda(N\sigma-F).
\]
The scalar bush \(p=c^5\) has \(\lambda=0\), and there is a size-six
child with \(\lambda\ne0\). This accounts for both early defect
directions, and assumes neither is zero.

There is a separate exact screen at \(\delta=0\): both directions
are linearly orthogonal to \(P_7\) with the signed weights; their
entire span is totally isotropic for the two weighted square
forms with multipliers \(1,X\), by comparing all two-child trees
of size \(13,14\). In cofactor coordinates the first tests leave
\(P_3\); the two forms are \(G_0,G_1\) with entries
\(\sum_i X_i^{u+v+j}/(b_i L'(X_i)^2)\), \(j=0,1\).
The replay checks a live degree-four leading coefficient and a
nonzero resultant with the derivative for the monic
\(\det(G_1-tG_0)\). If a common totally isotropic plane existed,
extend its basis to four coordinates. The pencil would have block
form \(\bigl(\begin{smallmatrix}0&C\\C^T&H\end{smallmatrix}\bigr)\)
and determinant \(\det(C)^2\), up to a nonzero constant change of
basis. This contradicts squarefreeness. So the two early directions
have joint rank at most one at zero slack. The final obstruction
below does **not** need this pencil result or assume either direction
is erased.

## 4. The modified fold still forces the prohibited repeat-free flag

Write \(Z_m\) for the nested residual span on true trees through
size \(m\). In (2) the old-late scalar purity through size six
already implies a **shallow** size-seven rank:
\[
                           B_c P_3\ \subset Z_7 .            \tag{3}
\]
Indeed the four actual size-seven vectors
\[
                 c^6,\quad c^3 A(c^2),\quad
                 c^2 A^2(c^2),\quad (A(c^2))^2
\]
have scalar late profiles with coefficients \(1,1/3,1/12,1/9\),
since none has a child larger than four. Their old decoder
discrepancies therefore give four polynomials vanishing at the
three old copies. Their top four coefficients have a strict
determinant by the replay, so they span the entire band. The top
four coefficients are coordinates on \(B_c P_3\) because its
cubic factor is monic. There is no use of the base table's later
residuals or of \(N\sigma=F\).

For any \(v\) the literal old copy evaluation and integration
identities give
\[
\begin{split}
 Z(X^k v)-X^k Z(v)&\in B_c P_{k+2},\\
 Z(Av)-N Z(v)-\kappa f_5(v)&\in B_c P_3.
\end{split}                                                  \tag{4}
\]
For example the second polynomial is \(J_c D(v_{\rm old})
-D(A_{\rm old}v_{\rm old})\), of degree at most six and
vanishing at all copies. Weighted integration by parts for
\(0\le j\le6\) gives, for arbitrary \(v\),
\[
 b^T X^j A v-\frac{b^T X^{j+1}v}{j+1}
             =D_j^T Z(v)+\Delta_j f_5(v),
 \qquad
 D_j=N^T(b_LX^j)-b_LX^{j+1}/(j+1),\quad
 \Delta_j=b_L^T X^j\kappa .                                  \tag{5}
\]
Here \(b_L\) denotes the late weights and the scalar degrees are
at most \(j+6\le12\). Apply the same formula for \(j\le7\)
to the true bush \(v=c^5\), where \(Z(v)=0\) and \(f_5(v)=1\).
Order fourteen forces \(\Delta_j=0\). Apply the second identity
of (4) to this same bush: since \(Z(Av)\in Z_7\), (3) gives
\(\kappa\in Z_7\). Thus the new free channel is annihilated in
both the weighted primitive and transported-residual tests; it
was not omitted from them.

Now (3), (4) and (5) give exactly the necessary conditions of the
[repeat-free fixed-fold rank and prefix obstruction](../dirk14-repeat-free-fold-rank-obstruction/README.md).
In detail, \(B_cP_{m-4}\subset Z_m\) by clock padding for
\(7\le m\le13\); \(D_j\perp Z_{13-j}\) follows from the true
weighted tree comparisons; and \(N^T(Z_m^\perp)\subset
Z_{m-1}^\perp\) for \(m\ge8\) follows from (4), since
\(B_cP_3+\mathbb R\kappa\subset Z_m\). Its rank-four cap uses
only these statements and causal restriction to the first eleven
reversed positions, not the stricter exact equality of the second
difference of (4) to a polynomial. The subsequent forced low
scalar and marked reads use only these consequences. The
first-five proper causal contradiction of that theorem therefore
applies here without change. All its distinctness, live-weight,
old-copy and scalar quadrature guards follow from Sections 1--2.
This proves the scoped no-go.

## Replay

With SymPy and python-flint installed, from this directory:

    python3 -B replay.py
    sha256sum -c SHA256SUMS

The executable runs the signed Gram, feature, shallow rank,
and size-seven pencil guards from the certified real algebraic
original. Exact zero consequences above follow from comparison
of actual rooted conditions, not from interval containment. The
underlying fixed-fold causal obstruction is a mathematical
dependency, not an additional executable input to this replay.
