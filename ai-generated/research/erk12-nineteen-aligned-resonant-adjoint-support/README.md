# Compensated ordinary scores recover the actual resonant fibre in the single-escape chart

Assume a real ordinary order-twelve strictly explicit tableau of width
nineteen, alignment, \((f_5,f_6)=(5,7)\), full spread
\(F_6=F_5+CF_5\), and an actual single-clock second adjoint.
Write \(W=L_5=\operatorname{Ann}E_6\); assume
\(\dim(W+WY)=6\), and let \(q=\dim(W/K)\) for its maximal
clock-invariant subspace \(K\). The [original
ledger](../erk12-nineteen-aligned-five-seven-full-spread-late-surplus/README.md)
and [resonance](../erk12-nineteen-aligned-fifth-single-clock-resonance/README.md)
leave \(q=1,3\) here. Superscript \(x\) below means actual localization
on the numerical clock \(x\), not pooling coefficients.

Use the [paired-clock primitive](../erk12-nineteen-aligned-paired-clock-commutator/README.md)
and its normalization \(N,Y\) by the nonzero support clock \(\alpha\)
of the second adjoint. In these coordinates \(d\) is supported at 1,
\(g=Nd,\ B=v+2d,\ \xi=2\tau\), and the first new \(g\)-clock distinct
from \(\tau,\xi\) is \(z\notin\{0,\tau,\xi\}\).
All chronological order below runs **backwards on original physical
stages**. The physical reflected clock corresponding to a normalized
\(x\) is \(\alpha x=1-c_i\).

**Results.** At \(q=1\), an explicit compensated ordinary row has its
first two distinct nonzero scored clocks exactly \(\xi,z\), and at
each it requires a later peer than the first nonzero \(g\). This does
not assume neutrality. If the original tableau is neutral
(\(\operatorname{diag}(b)F_6\subset K\)), the physical \(\alpha\xi,\alpha z\)
are two distinct interior fixed Lobatto nodes and \(\alpha\tau\)
is not a fixed node. In contrast, at neutral \(q=3\) the physical half
clock \(\alpha\tau\) **is** an interior fixed Lobatto node. The entire
two-dimensional invariant subspace is then determined:
\[
              K=\langle d,\ B^\xi-\eta e_{\rm orig}\rangle ,
\]
where \(e_{\rm orig}\) is the original forward first coordinate,
\(\eta=0\) unless \((\alpha\tau,\alpha\xi)=(1/2,1)\), and in this
exception \(\eta\) equals the positive ordinary pooled weight at
\(c=0\). The correction has \(Ne_{\rm orig}=0\). These are original
row-support conditions; none asserts an unrestricted stage exclusion.

## The exact third-clock primitive at \(q=1\)

Here \(K=\langle d,g^\tau,g^\xi,g^z\rangle\), and \(g\) has no other
active label. This is the invariant localization conclusion of the
resonance theorem together with the first-new-label result in the
paired-clock theorem. Define three actual numbers and an original row
\[
 t_\tau=-4/\tau^2,\quad t_\xi=1/\tau^2,\quad
 t_z=4\tau/[z^2(z-\xi)],\qquad
 \widehat b\coloneqq B-t_\tau g^\tau-t_\xi g^\xi-t_zg^z.
\]
These are the \(B/g\) ratios at the **first nonzero \(g\) on each
fibre**, including when \(d\) shares one of the clocks. Also
\(B=g=0\) at the first \(d\). All four subtracted or added localized
rows are in \(K\), kill constants, and hence kill every scalar mark.
Thus \(\widehat b\) retains the exact ordinary scalar moments, with
no individual positivity assumption. It vanishes at the first nonzero
\(g\) on each of those three labels and at the first \(d\).

Put \(P=X(X-\tau)(X-\xi)\), \(U=X^2(X-\xi)^2/4\).
The paired-clock formula \(V=NG=B U(Y)-\tau(Y-\xi)g\) gives
\[
 V=\widehat b\,U(Y),\qquad
 (Y-z)G=\widehat b\,(Y-z)P(Y).
\]
For the first equality use \(t_\lambda U(\lambda)=\tau(\lambda-\xi)\)
at \(\lambda=\tau,z\); both sides vanish at \(\xi\). For the second,
\(P\) vanishes at \(\tau,\xi\) and the remaining localized difference
is killed by \(Y-z\). The exact original commutator now gives the
ordinary primitive identity
\[
       N\{\widehat b\,[(X-z)U(X)]'(Y)\}
                   =\widehat b\,(Y-z)U(Y).                        \tag{1}
\]
Indeed its input is \((Y-z)G+V\). No shortened tableau or advance
of an unpaid fifth-grade row was used.

Until the first exceptional break, the earlier measured \(B/g\)
ratios make \(\widehat b\) zero at every nonzero clock. At the break
\(\widehat b_i=B_i-g_i/\tau^2\ne0\) by the exact incoming-sum
identity, and its clock is \(\xi\). There is a next distinct nonzero
scored clock: otherwise the true scalar moments fail on the square of
the hull of \(0,\xi\). At its first occurrence the advancing input
in (1) vanishes on all predecessors since \((X-z)U\) has double
roots at 0 and \(\xi\). Thus its clock must be the other root \(z\).
Here \(\widehat b\ne0\), whereas it was zero at the first nonzero
\(g\) at \(z\): this is a later original peer, not a second clock
name for the same row.

## The ordinary endpoint is pinned on the original first coordinate

The fixed set, in **physical** reflected coordinates, is
\[
 \mathcal N=\{0,1\}\cup Z(D),\quad
 D(X)=132X^5-330X^4+300X^3-120X^2+20X-1.
\]
The [neutral census](../erk12-nineteen-full-spread-neutral-head-census/README.md#1-work-on-original-clock-fibres-including-any-raw-origin)
derives its fixed pools without using \(L_4\) of rank four: all
that calculation needs is the genuine terminal marker
\(F(c)-e_{19}\in F_6,\ F=XD\), \(b_{19}=1/42\), neutrality and
the ordinary scalar moments. These hypotheses are supplied by the
late-surplus ledger. Reflection preserves the fixed set since
\(D(1-X)=-D(X)\).

Here are the stronger *individual* row consequences needed below.
At a nonfixed label, the localization of the genuine
\(\operatorname{diag}(b)(F(c)-e_{19})\in K\) is the nonzero scalar
\(F(c_i)\) times the whole ordinary score on that fibre; hence the
ordinary score localized there is itself in \(K\).
At physical reflected 1 (forward clock zero), let \(\eta_0\) be
the pooled weight there. Every forward pure through grade six
vanishes on literal forward 1 by the origin anchor. The ordinary
score localized on that fibre kills **all \(F_6\)** by neutrality:
for any \(w\in F_6\) the localized row \((bw)^{1}\in K\) kills the
constant. Therefore the localized ordinary score minus
\(\eta_0e_{\rm orig}\) kills both the pure space and the scalar
polynomials, hence all \(E_6\). Being clock-local, it belongs to
\(K\). In particular this assertion does not erroneously replace the
nonzero origin pool by zero. The only pair of nonzero fixed clocks
in ratio two is \(1/2,1\): the exact gcd of
\(H(X)=(X-1)D(X)\) and \(H(2X)\) is \(2X-1\) up to scale.

At \(q=1\) the row \(\widehat b\) is the unique representative of
\(v\bmod K\) with zero on the four preceding pivot reads: first \(d\)
and first \(g\) in each of its three labels. Independence holds
even if the labels of \(d,g\) coincide, since \(g=0\) on the
first \(d\) and is nonzero on its own pivot. These are exactly
the first nonzero row evaluations of the localized invariant
directions in reverse order. None of these pivots can be the
literal forward first coordinate: an echelon combination of its
localized directions would then be supported only there, contrary
to the zero constant read of every member of \(K\). Alternatively
the first nonzero \(g\) on each label has at least one subsequent
nonzero peer because its localized row has zero sum; the same
holds for \(d\). Thus \(\widehat b\) vanishes on each nonfixed
fibre and, on the physical origin fibre, is exactly
\(\eta_0e_{\rm orig}\) by uniqueness. Neither of its first two
distinct nonzero clocks can be physical reflected 1: at least a
third distinct nonzero scored clock must occur, by the squared-hull
test on the at most three labels \(0,\xi,z\). Hence
\(\alpha\xi,\alpha z\) are interior fixed nodes; the gcd guard now
makes \(\alpha\tau\) nonfixed.

## What occupies the second invariant direction at neutral \(q=3\)

In chronologies I and III with \(\xi\ne1\) normalized, the prior
resonance result gives exactly one invariant direction at each
of normalized \(1,\xi\), namely \(\mathbb Rd\) at 1. In II both
directions are at \(\xi=1\).
In II/III the previously scored \(\tau\) is outside the \(K\)-support.
Therefore \(\alpha\tau\) cannot be nonfixed, which would place its
nonzero ordinary row in a zero local \(K\)-space. It also cannot be
physical reflected 1: on that fibre the score would then be
confined to the literal forward origin, too late in reverse order
to precede the required doubled-clock score. In I,
\(\tau=1\) normalized. At the first \(d\) one has \(v=-2d\),
but a later original completion on \(\tau\), still prior to the first
\(\xi\) score, has \(B=v+2d\ne0\). If \(\alpha\tau\) were nonfixed,
its ordinary score would belong to \(\mathbb Rd\) and the first read
would give \(B=0\) on that fibre. If instead it were physical
reflected 1, the same first read would give \(B=\eta_0e_{\rm orig}\)
there, again contradicting that earlier completion. Thus
\(\alpha\tau\) is interior fixed in every case.

The gcd guard leaves either \(\alpha\xi\notin\mathcal N\) or exactly
\((\alpha\tau,\alpha\xi)=(1/2,1)\). Apply the preceding individual
ordinary row result on the doubled fibre, adding \(2d\) if it
shares normalized clock 1. It gives
\(B^\xi-\eta e_{\rm orig}\in K\), with exactly the \(\eta\) stated.
This row is genuinely independent of \(d\). At the first nonzero
\(g\) on \(\xi\), \(B_i=g_i/\tau^2\ne0\), and a later exceptional
repeat exists, so that read is not at the literal forward origin.
If the fibres are distinct their nonzero localizations are already
independent. If they agree, the first \(d\)-read has \(B=0\) and
is earlier than this first nonzero \(g\), so independence follows
from the two local evaluations. This proves the asserted description
of the **entire** two-dimensional \(K\), including the midpoint and
the fixed endpoint.

Written mathematical and characteristic-zero polynomial certificate.
The one-clock, one-escape and neutrality hypotheses have not been
discharged, and the real unrestricted nineteen-stage problem is open.

    sha256sum -c JOIN_INPUTS.sha256
    sha256sum -c SHA256SUMS
    set -o pipefail
    python -B check.py | diff -u check.expected.txt -
