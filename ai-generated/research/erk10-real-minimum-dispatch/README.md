# Real ERK order ten: complete stage-count dispatch

**Theorem.** The minimum number of stages of a strict explicit
Runge–Kutta method of rooted order ten over the reals is **15**.
The lower result excludes order *at least* ten at width at most
fourteen; the upper witness has exact order ten.

This index uses the proof sources at repository revision
32d77080398b823d22a6c75824501d83dd54fc0a and the existing native
upper certificate. Historical status lines in individual scoped
packets do not state this combined result.

A stage means a *physical row* of the actual strict tableau. No argument
below requires all output weights to be positive, distinct ordinary
clocks, distinct effective masks, or a reversed nonlinear order theorem.

## Ingress and the last possible zero count

The [native equality ingress](../erk10-native-equality-ingress/README.md)
gives the lower bound 14 over characteristic-zero fields. If equality
holds, the literal stage 14 is scored, has clock 1, and is exact
through grade four. The [equality ledger](../ERK10-FOURTEEN-STAGE-EQUALITY.md)
supplies the actual endpoint model and leading adjoint
\(h=2b(I-C)A-b(I-C)^2\), including \(h_{13}\ne0\) and \(c_{13}\ne1\).
Grade is tree size minus one. We use \(C=\operatorname{diag}(c)\),
\(B=\operatorname{diag}(b)\), and the pure
space \(F_j\) through grade \(j\). By the
[universal rank theorem](../erk10-universal-cubic-rank/README.md),
\(f_3=2\), and the native rank window gives \(f_4\in\{3,4\}\).
The quadratic error \(d=Ac-c^2/2\) is nonzero at actual stage 2.

Let \(z\) count literal zero output weights. There are at least six
distinct abscissae among stages with nonzero output weights.
Otherwise let \(Q(X)\) be the product of the linear factors for the
at most four such abscissae other than 1. The quadrature sum for
\((1-X)Q(X)^2\) is zero because the polynomial vanishes at each
abscissa with nonzero weight. Its degree is at most nine, and the
order conditions therefore identify this sum with its strictly
positive integral over \([0,1]\). This is a contradiction, regardless
of the signs of the individual weights. In particular \(0\le z\le8\). The
[visible-defect theorem](../erk10-global-real-cubic-invisibility/README.md)
gives \(Bd=0\) as soon as \(z\ge1\), and \(BF_3=0\) when \(z\ge4\).
The latter gives \(BF_4=0\) at \(f_4=3\), since \(F_4=F_3+CF_3\).

## Zero through three zero weights

| Actual count or rank | Independent exit |
| --- | --- |
| \(z=0\) | [All-live completeness](../ERK10-ALL-LIVE-COMPLETENESS.md). |
| \(z=1\) | \(Bd=0\) and the [one-invisible exit](../erk10-single-invisible-complete/README.md). |
| \(z=2\) | \(Bd=0\) and the [two-invisible exit](../erk10-two-invisible-complete/README.md). |
| \(z=3,\ f_4=4\) | The [balanced](../erk10-three-zero-quartic-balanced/README.md) and [unbalanced](../erk10-three-zero-quartic-unbalanced/README.md) leading-row exits, according as every physical clock pool of \(h\) is zero or not. |
| \(z=3,\ f_4=3\) | The [complete three-zero cubic-rank exit](../erk10-three-zero-cubic-complete/README.md). It uses the actual ghost-supported leading read, distinguishes the live, seen and silent physical origin, and never reads a virtual active \(r\)-value at a live dormant. |

In particular the stronger invisibility hypothesis \(BF_3=0\) from
the higher-zero strata is **not** used at three zeros by this dispatch.
The rank-three packet applies the appropriate width-preserving rooted
transformation only after proving its actual hypotheses: a live dormant
uses its literal zero \(r\) at its clock, a silent origin may be removed
from the tested reverse bank without treating its axis as pure, and a
seen origin sharing its clock with another ghost has a separate
Legendre-model argument. In the singleton four-distinct-amplitude
case the reflected square comes from three independent true
\((\ell,u,r^b)\) reads at old clock zero. No full reversed rooted order
or fictitious weight at a ghost is used.

## Four through eight zeros, quartic rank four

The [quartic live-rank cap](../erk10-quartic-live-rank-cap/README.md)
gives \(\operatorname{rank} BF_4\le1\). The
[single-clock exclusion](../erk10-quartic-rank-forces-multiclock-head/README.md)
forces multiclock \(h\), even when the rank-one line is not the line
of \(h\). If \(BF_4=0\), the
[invisible quartic chronology exit](../erk10-quartic-rank-zero-lobatto-exit/README.md)
applies. It removes dormant ghosts from the actual tested linear
bank and keeps the earliest reverse representative of each active
ghost group; nonzero cardinal primitive reads, not a count of
remaining slots, put the first four distinct active marks in front.
The [stock native chronology](../erk10-rank-zero-native-reverse/README.md)
formalizes this removal and strict-bank argument separately.
If \(\operatorname{rank} BF_4=1\), use the
[balanced](../erk10-balanced-lobatto-causal-grid/README.md) or
[unbalanced](../erk10-unbalanced-quartic-live-line/README.md) exit
according to the physical clock pools of \(h\).

## Four through eight zeros, quartic rank three

Here \(BF_4=0\). For an original multiclock \(d\), a multiclock
\(h\) with \(h\circ d\ne0\) exits by the
[two-multiclock proof](../erk10-original-two-multiclocks/README.md).
If \(h\circ d=0\), that proof gives at least four individually
pure dirty axes. With singleton \(h\), the
[original multiclock singleton proof](../erk10-original-multiclock-singleton-h/README.md)
either exits outright or also gives four individually pure dirty
axes. The [four original axes](../erk10-original-multiclock-four-axes/README.md)
exit covers just this actual multiclock residual in both cases.

For original single-clock \(d\), the
[rooted normalization](../erk10-single-dirty-axis-normalization/README.md)
either leaves the original tableau with literal \(d=d_2 e_2\) or
constructs another genuine strict order-ten tableau with that
literal error. It preserves the actual weights, \(f_4=3\),
\(BF_3=0\), and the true row \(h\). In particular the later count
of zeros and the single/multiclock status of \(h\) do not change.
This is not deletion of a stage or only a transformation of
linear reverse tests.

1. If \(h\) is singleton, the [normalized singleton exit](../erk10-single-dirty-singleton-complete/README.md)
   handles all such \(z\).
2. Otherwise, put \(r=Ae_2\). Its nonzero coordinates are ghosts
   other than 2: it belongs to \(F_3\) and its physical first
   two reads are zero. At \(4\le z\le7\), the
   [at-most-five outgoing clocks exit](../erk10-single-dirty-balanced-four-marks/README.md)
   and the [six distinct outgoing clocks exit](../erk10-single-dirty-seven-zero-dense-live/README.md)
   are exhaustive. Six distinct outgoing clocks require \(z=7\).
   The latter exit covers repeated and singular scalar surfaces
   within its actual physical schedule independently of \(z=8\).
3. At \(z=8\) the six genuine scored clocks are distinct. The
   [non-Lobatto exit](../erk10-eight-zero-nonlobatto-complete/README.md)
   is direct. The [Lobatto exit](../erk10-eight-zero-lobatto-complete/README.md)
   either derives a paid mixed-square contradiction or revives
   actual stage 1 by a rooted transfer to \(z=7\). That transfer
   is **one-way** in this dependency chain; neither seven-zero exit
   invokes an eight-zero argument.

## Coefficient domains and verification boundary

This covers every actual width-fourteen tableau. The native floor
already rules out smaller widths. Equivalently, any hypothetical
strict width-\(s\) tableau with \(s<14\) can be padded to width
fourteen by adjoining zero rows and zero output weights. Keep every
original entry, put zero in every new matrix or output coordinate,
and keep the original \(s\) rows first. Strict lower triangularity
is unchanged and each original rooted stage read is unchanged by
induction on the tree; the new coordinates have zero output
weights. Thus padding has no need to preserve irreducibility,
distinct clocks, or distinct rows. These were never extra
hypotheses on the width-fourteen exclusion.

The [native order-ten upper witness](../erk10-stepanov-native-upper/README.md)
checks Stepanov's literal 15-stage tableau through all rooted conditions
and includes a failure at order eleven. The written lower proof has
native equality ingress and reviewed local Lean and exact arithmetic
certificates. There is no single Lean theorem yet representing the
whole width-fourteen atlas on the repository's ordinary rooted
tableau predicate.

Real nonexistence at any fixed width transfers to every ordered
coefficient field: embed in its real closure and use completeness of
real closed fields for the finite polynomial sentence expressing
strictness and rooted order conditions through ten. Denominators
are fixed rational integers and can be cleared before this transfer.
The fifteen-stage witness transfers to all real closed fields and is
also natively checked over the real algebraic numbers. The
[rational sixteen-stage witness](../erk10-sixteen-rational-portfolio/README.md)
gives a rational upper bound of 16; embedding the rationals in the
reals gives a rational lower bound of 15. This says nothing new about
lower bounds over unordered coefficient fields or arbitrary rings.
