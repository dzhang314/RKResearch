# Both cubic disagreements must precede the first positive fixed stage

Consider the remaining real nineteen-stage, thirteen-clock minimal-donor chart with two cubic-varying labels. Suppose **both** changing labels, \(e=2s\) and \(H=sh\), are nonfixed. Write \(y\) for the first positive fixed abscissa in original physical order and \(t\) for the interior donor with three Gaussian targets.

**Theorem.** Both cubic classes on each changing fibre occur before \(y\). At least four distinct nonzero clean labels occur before \(y\), which is at physical stage 9 or 10. If \(y=t\), **all five** nonfixed clean labels and both changing classes already occur, \(t\) first appears at stage 10, and the first nine stages are exactly the origin, the dirty site, the five nonfixed clean labels and the second occurrence of each changing label. No alignment of the ordinary Gaussian cubics is assumed.

## Why the single-disagreement prefix cannot persist to a fixed row

All fixed fibres are one-dimensional, so every fixed stage is truthful through grade six. The cubic vanishes at the origin, the pure dirty site, and every fixed stage. The first two different cubic reads at \(e\) precede the third distinct nonzero clean label, as in the [original earliest-disagreement argument](../erk12-late-surplus-one-adjoint-solitary-fixed-rank/README.md).

At least four distinct nonzero clean predecessor labels are needed at \(y\). With at most three, the first three zero moments on the cubic, multiplied by \(1,z,z^2\), force its transfers to vanish separately at every such label by Vandermonde. If there are three labels, at least one is ordinary (nonvarying) and cubic-active: the first distinct nonzero labels \(1,2,x\) in normalized units have initial cubic values \(-1/4,1,P(x)\ne0\). The third value follows directly from the clean moment of \(X(X-1)(X-2)\); it does not assume anything about earlier cubic classes. Thus on that ordinary label the grouped scalar weight must be zero as well. In all cases the fixed row's scalar degree-five quadrature has at most two genuinely weighted nonzero clean labels \(U\) and the origin; dirty weights total zero. This is impossible since \(X\prod_{u\in U}(X-u)^2\) has degree at most five, vanishes on every weighted site, and has nonzero oriented integral to any nonzero endpoint.

Suppose the second varying label \(H\) still has at most one cubic class before \(y\). The first four distinct nonzero clean labels are aligned by the [quartic induction](../erk12-late-surplus-one-adjoint-solitary-offgauss-four-clean/README.md): on all prior sites \((z-2)v=B(z)=z^2(z-2)^2/4\), where the factor removes ambiguity at 2. A truthful fixed row cannot follow an entirely aligned prefix, since its zero marked integral would equal the nonzero oriented integral of \(B\). Therefore a fifth distinct nonfixed clean label \(w\) must appear before \(y\) and must depart from this formula. There are only five nonfixed clean labels in all. By the [regular-Gaussian exclusion](../erk12-late-surplus-one-adjoint-thirteen-regular-gaussian-exclusion/README.md), at least one ordinary Gaussian site fails the cubic alignment. Hence this fifth label is an ordinary Gaussian site. Its fifth-grade value is \(\chi_w=J(w)+D_0(w)v_w\), since all its predecessors were cubic-aligned. All other labels still have the aligned fifth value \(K(z)\), including both classes at 2. Thus the first fixed row sees a single mismatch in \((z-2)v,z(z-2)v,\chi\). The [single-mismatch fixed-row calculation](../erk12-late-surplus-one-adjoint-solitary-single-gauss-prefix/README.md) forces the ratio of the physical Gaussian abscissa \(sw\) to the physical fixed abscissa \(y\) to have degree three over \(\mathbb Q\). Both belong to the fixed Gaussian splitting field of degree dividing eight. This proves that the second class at \(H\) must precede \(y\).

The origin, dirty abscissa, four or five distinct nonzero clean labels, and one extra read on each changing fibre give at least eight physical predecessors. The six nonzero fixed compensated scores and four distinct zero-compensated reverse pivots are disjoint from the prefix before the first positive fixed stage by the [reverse position count](../erk12-late-surplus-one-adjoint-neutral-order-six-prefix/README.md). At most nine physical predecessors are available. Five distinct nonzero clean predecessors use all nine.

## A restriction on a four-label prefix

Suppose there are exactly four distinct nonzero clean abscissae \(1,2,x,w\) before \(y\). If \(H/y\) lies in a field of degree a power of two over \(\mathbb Q\), then \(h=x\) and its second cubic class must appear **strictly before the first \(w\)**. Otherwise all four first reads are aligned, and only \(H\) can later introduce a mismatch. To justify this even if \(h=1\), a row with earlier clean abscissae only \(0,1,2\) obeys \((z-2)v=B(z)\) by scalar moments. Once \(x\) is present but before \(w\), the quartic identity at \(z=1\) still forces \(v=P(1)\) because \(x\ne1\). If \(h=w\), or \(h=x\) does not change before \(w\), the ordinary first-four induction applies directly. In each of these cases, on both the first and first-changed class at \(h\), the predecessors up to that change give the same affine law \(\chi=J(h)+D_0(h)v\). All other predecessor input values were fixed before the change. There must be a mismatch before a truthful row, so the single-mismatch calculation now forces \(H/y\) to have degree three. This contradicts the field hypothesis.

## A Gaussian donor cannot be the first fixed row after only four labels

Suppose \(y=t\). On the origin and all **five** eligible nonfixed clean labels its degree-five pooled quadrature is unique, whether or not all six have previously appeared. Thus all three Gaussian labels precede \(t\), with their Gaussian weights. Both changing fibres already occur.

If neither changing label is Gaussian, the Gaussian triple and the two changing labels already use all five. If \(e\) is Gaussian, a four-label prefix would consist of the Gaussian triple and \(H\); necessarily \(s=H=e/2\), since \(s\) is not Gaussian when \(e\) is Gaussian. The latter noncollision follows at the common field place for all 15 possibilities in the [balanced-prefix census](../erk12-late-surplus-one-adjoint-thirteen-two-fibre-balanced-prefix/README.md). But \(H/y\) then lies in the fixed Gaussian field, and the four-label restriction would require \(h=x\), not \(1\).

Only \(H\) Gaussian and \(e\) non-Gaussian remains (they cannot both be Gaussian). With four labels the prefix is the Gaussian triple and \(e\). The first \(s\) is Gaussian, not its midpoint since \(e\ne t\). Again \(H/y\) belongs to the fixed Gaussian field. Thus the first four distinct nonzero clean labels are \(1,2,h,w\), with the second class at \(h\) appearing before \(w\). In particular \(s,H,sw\) are the three Gaussian nodes. At both reads of \(h\) all clean predecessors remain cubic-aligned, so writing \(\kappa=D_0(h)/(h-2)\), the fifth-grade fibrewise-constant defect \(\psi=\chi-\kappa(Z-2I)\mathbf v\) has values
\[
                   \psi_s=K(1)-\kappa B(1),\qquad \psi_H=J(h).
\]
Let \(\omega_s,\omega_H,\omega_{sw}\) denote the three proportional Gaussian weights. The zero Gaussian mean of \(g=(Z-hI)(Z-2I)\mathbf v\) fixes the *actual* cubic on the fourth label:
\[
              v_w=-\frac{\omega_s(1-h)B(1)}
                                {\omega_{sw}(w-2)(w-h)} .
\]
At the first physical \(w\), let \(m_i\) denote the clean incoming scalar moment of degree \(i\). The true scalar identities give
\[
 m_1=w^2/2+2v_w,\quad m_2=w^3/3+4v_w/3,\quad
 m_3=w^4/4+(2-w)v_w .
\]
Since the only nonzero clean predecessor labels are \(1,2,h\),
\(m_4=(3+h)m_3-(2+3h)m_2+2hm_1\) by their cubic nodal polynomial. The actual clean quartic discrepancy now determines
\[
                \chi_w=\tfrac54(m_4-w^5/5)+(w^2-2/3)v_w .
\]
No coefficients on the two classes of \(H\) were separately assigned. For the two outer choices of \(s\) and two remaining choices for \(H\) at each donor, the characteristic-zero expression
\[
           \omega_s\psi_s+\omega_H\psi_H+
                     \omega_{sw}\bigl(\chi_w-\kappa(w-2)v_w\bigr)
\]
is nonzero: the replay checks all 20 nonzero residues and all connecting denominators at the compatible fixed-field place. This contradicts the true zero Gaussian mean of \(\psi\). All four-label alternatives are excluded when \(y=t\).

The conclusion is about original physical order and does not require \(y=t\) in all methods. Run the pinned input verifier and the Python replay with SymPy and python-flint.
