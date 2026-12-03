# The four-site simultaneous crop: genuine late unit or a last-head constraint

Assume the original strictly explicit width-25 ordinary order-sixteen
paid-field four-first-seed-site chart of the
[simultaneous crop](../erk16-width25-eighth-nine-two-first-seed-double-crop/README.md).
Thus \(f_8=9\), the first-seed rows are opposite-signed
pairs on distinct reflected clocks \(a,z\), \(a\) finishes
first, and
\[
                  Ns_a=h,\qquad Ns_z=-h+\kappa s_a.
\]
Keep \(B=\Pi AR,\ \beta=R^{\mathsf T}b\) and
\(\lambda_a,\lambda_z,\delta=\lambda_a-\lambda_z,
\eta=a\lambda_a-z\lambda_z\) from that crop.
Here \(\lambda_a,\lambda_z\) are the actual output-to-seed
ratios at the respective original finishers; \(\lambda_z\ne0\).
Let \(i_h\) be the last nonzero physical \(h\)-site, which
is retained. The chronology is the true order of stages,
not an order of numerical abscissae. Throughout \(16!\ne0\).

* All live crop weights strictly after \(i_h\) have
  reflected clock zero. If such a weight exists, then
  \(\eta\ne0\), a strict rank-one correction earns a
  genuine width-23 order-fifteen tableau with actual
  zero first seed and quadratic seed \(-2\eta h\), and
  \(h\) has at least eight distinct numerical labels.
* If no such weight exists, then \(\beta_{i_h}\ne0\) and
  \(r=y_{i_h}\ne0,\ \delta\ne0,\ 2\eta=r\delta\).
  In that case the original terminal is the \(z\)-finisher,
  with \(z\ne0,\ \lambda_z=-1/z\), and
  \[
            r\ne2a,\qquad
            \lambda_a=\frac{r-2z}{z(2a-r)},\qquad
            \kappa=-z(1+a\lambda_a).
  \]
  This is a necessary **no-late-weight constraint**, not
  a contradiction or an assertion that this layout exists.

## 1. Live crop weights strictly after the last head site

A retained off-pair weight is unchanged from the original.
The [terminal-free late-weight theorem](../erk16-width25-eighth-nine-two-first-seed-unguarded-late-weights/README.md)
already gives its unit forward clock if live after \(i_h\).
A retained pair mate strictly after \(i_h\) has its later
original mate strictly after \(i_h\) as well. Its crop weight
is the ordinary sum of the two original weights. At a
nonzero reflected clock this sum vanishes by the same
terminal-free theorem. Thus all actual live crop weights
strictly after \(i_h\) have reflected clock zero.

If the suffix is live, the two-read strict repair equation
has image the line \((u,0)\) there. Since the repair cannot
give true order sixteen at width 23, the required second
read \(\eta\) is nonzero. Take the physically latest live
crop site \(t_*\); it is in this suffix. Choose a vector
\(v\) supported at \(t_*\) with \(\beta^{\mathsf T}v=\delta\),
which is possible since \(\beta_{t_*}\ne0\).
Then \((Y\beta)^{\mathsf T}v=0\).
With \(B^+=B+v h^{\mathsf T}\), the size-fifteen comparison
of the simultaneous crop now gives ordinary order at least
fifteen. The top order-sixteen repair fails, so it has
exactly ordinary order fifteen. In particular the update
does not silently repair the quadratic seed: its actual rows
are
\[
             (B^+)^{\mathsf T}\beta-Y\beta=0,\qquad
       2(B^+)^{\mathsf T}(Y\beta)-Y^2\beta=-2\eta h.
\]
It is strict, preserves the clocks, and changes no rooted
profile through size fourteen. This claim does not require
the original terminal to survive the two-pair deletion.

## 2. The corrected last live unit pays the reverse support cutoff

Write \(\mathcal L_j=R^{\mathsf T}L_j\) for the **projected
original** monomial flag, not a monomial flag at a fictional
new order. For \(j\ge2\) it contains \(h\), since \(h\in L_2\)
and is supported entirely on retained coordinates.
Its \(Y\)-advance is direct. Its actual \((B^+)^{\mathsf T}\)
advance is in \(\mathcal L_{j+1}\): transposing
\(AR=RB+\ell h^{\mathsf T}\) shows that compared with
\(R^{\mathsf T}N\) the difference is a multiple of \(h\),
also after the update. Likewise the true \(\beta\)-weighted
primitive discrepancy for every polynomial of degree at
most \(j+1\) belongs to \(\mathcal L_{j+1}\) when \(j\ge2\).
Indeed the original discrepancy belongs to \(L_{j+1}\)
by the
[paid primitive law](../erk-native-paid-primitive-and-physical-reverse-port/README.md);
comparison gives its projection plus a multiple of \(h\).
Every original flag pairing
\(\mathcal L_j\subseteq(E_{14-j}^{+})^\perp\) in the
windows used below follows by testing on the actual lifted
low-grade profile of \(B^+\), which is still exact.

These projected flags vanish at and after \(t_*\).
The true \(\beta\)-primitive discrepancies do so by strictness,
zero \(\beta\) after its last live row, and \(y_{t_*}=0\).
The correction \(h\) vanishes there, and the two operations
\(Y,(B^+)^{\mathsf T}\) preserve a zero suffix. Projecting the
original flag recursion, starting with \(\mathcal L_0=0\),
therefore proves the vanishing. In the low indices the
projected pair rows already vanish, and the same discrepancy
comparison has support zero on that suffix.

For \(j=8,9\), the other annihilator dimension bound can
be debited by one. Indeed \(t_*\) has genuine nonzero output
and unit forward clock on a true order-fifteen tableau.
The [paid endpoint Cauchy theorem](../../lean/RKCert/ReviewedNative/EndpointCauchy.lean)
excludes its literal unit vector from \(E_6^+\) and \(E_5^+\).
Thus
\[
 \dim\mathcal L_8\le23-(f_6+7)-1\le9,\qquad
 \dim\mathcal L_9\le23-(f_5+6)-1\le11 .
\]
Here the respective pure rank lower bounds are \(6\) and
\(5\), unchanged from the original paid tableau.

The original cyclic count already gives at least six
numerical \(h\)-labels. If there are exactly six, the
completed hull \(hP_{\le5}(y)\) is a rank-six invariant
subspace of \(\mathcal L_7\). If there are exactly seven,
\(hP_{\le6}(y)\) likewise has rank seven in \(\mathcal L_8\).
The subspaces kill the constant by the original signed
\(h\)-tests. Apply the
[paid reflected failed-clock bound](../../lean/RKCert/ReviewedNative/ReverseClockGain.lean)
to the actual order-fifteen crop, and the
[arbitrary chronological outgoing Hermite gain](../erk-native-paid-reverse-clock-gain/RKPaidOrderedNodalGain.lean)
with reversed order, with this invariant subspace as input
and the next **projected original** flag as the output.
The respective gain charges are four and five. The required
primitive degrees are at most seven and nine; the true
discrepancies and transpose advances were just shown
to lie in those target flags. The field denominators and
the failed-clock tests cost at most ten. The lower bounds
\(6+4=10\) and \(7+5=12\) contradict the two debited bounds.
Therefore there are at least eight numerical \(h\)-labels.
This is a support restriction, not a stage-count exclusion.

## 3. No late crop weight

Now suppose all crop weights strictly after \(i_h\) vanish.
At \(i_h\), strictness makes both uncorrected transpose reads
\(B^{\mathsf T}\beta\) and \(B^{\mathsf T}(Y\beta)\) zero.
The true two seeds in the simultaneous crop give
\[
                       \delta h_{i_h}=r\beta_{i_h},\qquad
                       2\eta h_{i_h}=r^2\beta_{i_h}.
\]
The two coefficients \(\delta,\eta\) cannot both vanish
since \(\lambda_z\ne0\) and \(a\ne z\). Hence
\(r\beta_{i_h}\ne0,\ \delta\ne0\), and \(2\eta=r\delta\).

The original physical terminal has nonzero weight by the
existing order-sixteen floor. If it were not a first-seed
site, it would survive the simultaneous crop with that
nonzero weight, strictly after \(i_h\). Thus it is the
latest first-seed site, the \(z\)-finisher, and its terminal
first seed is \(-z b_t\ne0\). This gives
\(z\ne0,\ \lambda_z=-1/z\).
The equality \(2\eta=r\delta\) becomes
\[
                   (2a-r)\lambda_a=r/z-2 .
\]
If \(2a=r\), it would force \(a=z\), impossible.
This proves the displayed formula for \(\lambda_a\);
it may be zero.

On the original rows strictly after \(i_h\) the weight
vector equals \(\lambda_a s_a+\lambda_z s_z\).
On finishers this is the definition, on retained late
mates it follows from their vanishing crop pair sums,
and on off-pair sites it follows from their vanishing
unchanged crop weights. Read the original first-seed
equation at the earlier \(a\)-finisher \(i_a>i_h\).
All its actual transpose donors are strictly later.
The displayed suffix weight therefore makes
\((Nb)_{i_a}=\lambda_z\kappa(s_a)_{i_a}\), since
\(h_{i_a}=0\); the original first-seed equation makes
the same value \((1+a\lambda_a)(s_a)_{i_a}\).
Canceling the individual nonzero \((s_a)_{i_a}\) and
using \(\lambda_z=-1/z\) gives the final formula for
\(\kappa\). No step divided by \(\lambda_a\).
