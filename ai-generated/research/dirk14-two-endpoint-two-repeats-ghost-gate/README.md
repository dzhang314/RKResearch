# Two proper repeats with one zero pool fail the retained two-endpoint order-thirteen fold

In the two-late-endpoint topology of the
[exact 20-stage order-twelve construction](../dirk14-seven-old-two-late-endpoints-order12/README.md),
two different proper repeats do not yield ordinary order thirteen if
one repeat is zero pooled and the other has live pooled mass. Both
copies of each pair are individually live. All physical placements
of the two repeated labels among the nine proper positions are
covered, with no prescribed \(D_1,D_2,D_3\) ties or clock signs
beyond strict properness. This uses the retained \(D_6\perp Z_7\)
condition (automatic at true order fourteen), and is not an
unrestricted stage bound.

## Actual source pads and which repeat must be flat

Use the same old seven rows, degree-four decoder, first two zero
raw helper rows, exact three restores, actual \(D_0=0\),
signed scalar precision through degree 13 and literal fold.
After the nine proper physical rows, the two new live endpoint
rows occur in order \(X=1,0\), \(X=1-c\).
There are seven distinct proper labels, of which six are actually
weighted after pooling. Scalar positivity and uniqueness give
the [exact six-label Lobatto hull](../dirk14-seven-old-six-live-labels-lobatto-cap/README.md)
\[
 L(U)=(429U^6-495U^4+135U^2-5)/429,\quad U=2X-1,
 \qquad B(U)=U^2-1 .
\]
The zero-pooled extra proper label is \(a\), distinct from all
those and the endpoints. Its physical rows are not removed.

The [actual order-thirteen budgets](../dirk14-seven-old-two-late-endpoints-order13-retained-cap/README.md)
give \(D_0,\ldots,D_6\perp Z_7\) with the retained seventh group,
and \(d=D_1\perp Z_{11},\ D_2\perp Z_{10}\).
These last spaces contain the evaluated endpoint-factor
\(BP_8,BP_7\), respectively, and the two helper units.
Thus each source has proper values only in the two physical
pair-difference directions \(E_\ell,E_a\) of the live pooled
repeat and zero pool. At the raw \(X=0\) stage all defects
are zero by \(D_0=0\). Let \(e\) be the raw \(X=1\) unit.
The endpoint coefficients of \(d,D_2\) differ by \(w_1/6\ne0\)
by their actual column moments, so at least one is nonzero.

For any \(v\perp Z_m\), unary/padded actual profiles give
\(N^\top(U^jv)\perp Z_7\) as long as \(7+j+1\le m\).
The correction has degree at most \(5+j\) and the endpoint
factor, already killed by the source. Thus on \(Z_7\) we
can separate all nonzero support axes of each \(d,D_2\)
by polynomials of degree at most two in \(U\), as they are
supported at only three distinct labels (the endpoint and the
two pairs). In particular the actual \(X=1\) output of \(Nq\)
is zero. If a pair-difference component is nonzero in either
source, both outputs of that **physical** pair are equal on
\(Z_7\), called flat here.

If neither \(d\) nor \(D_2\) has a proper component, they are
endpoint-local and \(T=N^\top e\perp Z_9\). The \(BP_6\)
budget of \(Z_9\) forces \(T\) proper vertical on the seven
distinct proper labels. At the actual last proper column,
\(D_0,d,D_2\) are zero, so support \(\{0,y,1\}\) pays all
degree-two moments for \(\int_0^y\). Its exact \(X=1\) tap
\(-w_y y^3/[6w_1(1-y)]\) is nonzero, so \(T\) has a
nonzero proper pair component. Its two true source pads
on \(Z_7\), after the already zero \(X=1\) output, separate
whichever of its at most two pair components are live.
Thus at least one pair is flat on \(Z_7\) in **every** case.

## Live pooled repeat flat: two quadratics in the ghost label

Let \(b,c\) be the first two distinct effective proper labels
in physical first-appearance order. Use the actual inputs
\[
 q_j=U^j B(U)(U-a)(U-b)(U-c),\qquad j=0,1,
\]
with both helpers set to zero. They are in \(Z_7\).
Every proper row through the first \(c\) can only see
labels \(a,b,c\), so has zero output on these inputs.
If \(b\) or \(c\) is repeated, its later output is zero
as well by flatness of the **live pooled** pair.
The \(X=1\) output is zero by the sources above.
The only possibly nonzero weighted outputs have labels
among the other four effective proper labels, the zero-pool
label \(a\), and the new \(U=-1\) endpoint. Keep \(a\)
even if its two ghost outputs are not flat: their actual
weighted sum may be nonzero.

The degree-six support polynomial
\[
 P_6=(U+1)(U-a)\!\!\prod_{\substack{L(u)=0\\u\ne b,c}}\!(U-u)
\]
vanishes on these real weighted outputs. The seven true
moments on \(q_j\) give \(I(P_6 Jq_j)=0\), where
\(I=\frac12\int_{-1}^1,\ Jf(U)=\frac12\int_U^1f\).
By exact scalar precision through 13, only the two
effective labels \(b,c\) survive in this integral
(\(+1\) gives \(Jq(1)=0\), and \(-1\) is a root).
With \(C(U)=B(U)(U-b)(U-c)\), they give the two quadratics
\[
 f_j(a)=\sum_{v=b,c}K_v(v-a)
             \big(J(U^{j+1}C)(v)-a J(U^j C)(v)\big)=0,\quad
 K_v=w_v(v+1)\!\!\prod_{\substack{L(u)=0\\u\ne b,c}}\!(v-u).
\]
There are only 15 unordered pairs \(b,c\); both chronological
orders produce the same two equations. Exact outward root
enclosures of \(L\) certify every Sylvester resultant
strictly nonzero (absolute value greater than \(10^{-30}\)).
None of the two systems of true coefficients can have a
common ghost label, even with both ghost rows active.

## Zero-pooled pair flat: one skipped effective singleton

If only the zero-pooled pair is flat, its weighted sum
in every actual moment is zero, since its two weights are
opposite and outputs agree. If the first effective label
\(b\) is a singleton, use
\(q=B(U)(U-a)^2(U-b)^2\) with zero helpers.
The actual \(b\) output is zero by chronology; the hubs
before it were only at the zero label. The possible
weighted support is other five effective labels and
\(U=-1\), so a degree-six support polynomial gives
\(w_b P_6(b) Jq(b)=0\) exactly. But
\(Jq(b)<0\), as \(q\le0\) and not zero on \((b,1)\),
and the other factors are live.

Otherwise the first effective label \(b\) is the live
unflat repeat; the second distinct effective label \(c\)
is singleton. Use the previous \(q_j\) on \(a,b,c\).
The true singleton \(c\) output is zero; keep the later
\(b\) output as a possible receiver. Again there are at
most five remaining effective distinct labels and
\(U=-1\). Their degree-six support now gives only
\(w_c P_6(c)Jq_j(c)=0\), so \(Jq_0(c)=Jq_1(c)=0\).
Writing \(Q_i=J(U^i C)(c)\), these are the original
two affine equations \(Q_1-aQ_0=Q_2-aQ_1=0\).
Thus \(Q_0Q_2-Q_1^2=0\) is necessary, whether or not
either quotient would be defined. All 30 ordered
Lobatto choices \(b,c\) have strictly nonzero
determinant with absolute value \(>10^{-30}\),
verified with independent exact isolating intervals.

Both kinds of flat repeat have now been exhausted.
No sign inference about an unidentified common root
or chronological numeric order is used. The replay
is finite and checks strict algebraic determinants,
not a numerical fit or a sampled scalar clock search.

## Replay

Python 3, SymPy and python-flint. The analytic proof depends
on the linked literal endpoint fold and actual grade budgets;
the executable root and determinant audit is standalone.

    sha256sum -c SHA256SUMS
    python3 -B replay.py | diff -u expected.txt -
