# A one-row saving in the fourth-child-defect inlet

A real explicit tableau carries both beta-4 and beta-5 identities
through tree order six on only nine physical stages. A nonunit
duplicate then gives beta-4 through order seven on ten stages,
and a guarded unit gives beta-3 through order eight on eleven.
These are weighted rooted-tree identities, not ordinary
Runge–Kutta order claims.

Let \(F_t=(t!/|t|)\boldsymbol{\Phi}_t(A)\), so a beta-\(m\) row
through tree order \(d\) has \(qF_t=\ell_m(X^{|t|-1})\) for
\(|t|\le d\), where \(\ell_m(X^j)=j!/(j+m+1)!\).
Write \(D\) for the common normalized size-four child
deviation from the fourth power of the clock on the newer
weighted stages. The chosen primitive tape gives exact
children of sizes at most three and a controllable \(D\).

## The old raw pair supplies one early adjoint clock

Set
\[
d_0(X)=X^4-\frac{12}{11}X^3+\frac{18}{55}X^2-\frac4{165}X.
\]
Its beta-4, beta-5 and beta-6 moments vanish; \(D\) will be a
nonzero multiple of \(d_0(c)\) on the newer sites. Choose the
old raw clock \(e\) to be its middle nonzero real root,
about \(0.34331343\). The old raw stages 4 and 5 share this
clock, and their weighted combination with relative weights
\(2/3,1/3\) has exactly the scalar profiles on every rooted
tree through order five. The verifier checks this in the
actual old rows, not by assigning either rough stage an exact
profile.

Let \(z=11/50\) be physical clock 6 and \(r,a,b\) the next
three clocks. The five genuine abscissae for the outputs
on nine stages are \(0,z,r,a,b\). With
\(P_3=X(X-z)(X-r)\), \(P_4=(X-a)P_3\), and
\(L=(X-e)P_3\), set
\[
 \lambda=\ell_5(L)/\ell_6(L),\qquad
 1-a=\frac{5\ell_5(P_3)-6\lambda\ell_6(P_3)}
           {\ell_4(P_3)-\lambda\ell_5(P_3)},\qquad
 b=1-\frac{6\ell_6(P_4)}{\ell_5(P_4)}.
\]
The remaining scalar equation
\(5\ell_5(P_4)=6\lambda\ell_6(P_4)\)
gives \(\lambda=5/(1-b)\) and both
\(\ell_4((X-b)P_4)=0\) and \(\ell_5((X-b)P_4)=0\).
These moment identities make the beta-4 and beta-5 scalar
quadratures on \(0,z,r,a,b\) exact through degree five and
give their literal relation \(r_4(I-C)=5r_5\).

The earlier beta-5 and beta-6 rows \(p_5,p_6\) use the
distinct clocks \(0,z,r,a,e\) and the actual raw pair at \(e\).
They are exact through tree order five: they have the
required scalar moments through degree four, and their
only extra supported size-five term is \(D\), paid by
the polynomial moment and \(d_0(e)=0\). The chosen \(\lambda\)
makes \(p_5-\lambda p_6\) have zero physical stage-8
coordinate, while \(r_4-\lambda r_5\) has zero stage-9
coordinate and a nonzero stage-8 coordinate.

## Actual row solves

First adjust row 8 so that its adjoint under
\(r_4-\lambda r_5\) becomes \(p_5-\lambda p_6\).
The correction acts on stages 1–7 and is obtained by
dividing the corresponding row difference by the nonzero
stage-8 coefficient. It annihilates every actual original
profile through order four. This is checked before using
the correction; both the through-three primitives and
\(D\) therefore stay unchanged at the corrected stage.
The raw-pair coefficient in the adjoint difference is nonzero.

Then choose row 9 by solving \(r_5 A=p_6\).
Together with the first row solve this yields \(r_4 A=p_5\).
The original rooted recursions check both weighted rows on
all 37 rooted trees through order six. Their primal output
weights do not use the early raw pair.

On ten stages split the weight at \(b\) in half and choose
the new row so its beta-4 adjoint is the proven beta-5 row.
This is a genuine nonunit repeat, not a nominal label:
the two physical stages agree in every normalized child
primitive through size five, and the resulting beta-4 row
passes all 85 original profiles through order seven.
On eleven stages use the guarded clock 1, with nonzero
weight, to extend beta-3 through order eight, checking
all 200 profiles independently in both recursions.

## Exact real coefficient field

The gate is obtained by eliminating \(e\) between its cubic
and the remaining scalar equation, quadratic in \(e\) after
clearing denominators. The selected \(r\)-root is isolated in
\((0.08490450,0.08490452)\) by rational opposite signs of
an irreducible degree-twelve polynomial. The linear
subresultant expresses \(e\) as a rational function of \(r\).
The checker re-evaluates the original cubic and scalar
equations in this exact quotient, checks denominator
invertibility, then performs both rooted-tree recursions
on the final tableaux.

The extra saved physical row leaves more room for the
remaining beta transfers; this construction by itself
does not certify any ordinary ERK order-12 endpoint.

Replay with `python verify.py` from this directory, with python-flint
available and `RK_RESEARCH_DIR` set to the parent research directory.
