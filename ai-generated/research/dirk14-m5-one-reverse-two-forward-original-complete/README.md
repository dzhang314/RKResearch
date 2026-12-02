# Original real DIRK14 width 19: the M5 one-reverse, two-forward case is impossible

**Result.** A real ordinary lower-triangular order-14 tableau with
19 stages and the **original** full-eleven rank sequence
\[
(\dim E_7,\ldots,\dim E_{11})=(14,15,17,18,19)
\]
cannot have clock-invariant reverse and forward core dimensions
\((k,z)=(1,2)\). Thus this excludes a whole physical \(M_5\) rank
case, including both kinds of numerical signed pool. It does not
claim that the other double-gain ranks are impossible. The
documented unrestricted real DIRK14 interval is still **19–21**.

## 1. Original-chart binding and the rank split

Use the [original full-eleven dispatcher](../dirk14-width-nineteen-full-eleven-dispatch/README.md),
§§1–2, and its earlier [non-full exclusion](../dirk14-width-nineteen-nonfull-closure/README.md).
Here a grade is tree size minus one; \(E_j\) is the original
stage-vector span and \(F_j\) its pure zero-model part. In the actual
tableau, \(C(2)\), the zero forward first row, \(c_s=1\), \(Ae_s=0\),
\(e_s\in E_7\), \(b_s\ne0\) and the two exact reflected adjoints hold.
The \(E_8\to E_9\) double gain is precisely the single \(M_5\) surplus
in the table. In particular this does not use a folded tableau,
formal signs of the raw ordinary weights, or an extra terminal
assumption.

Write \(U_r\) for the largest clock-invariant subspace of
\(M_6=\operatorname{Ann}E_7\), and \(U_f\) for the analogous subspace
of \(F_6\). The true reverse rank vector is \((1,2,4,5,6)\)
at \(M_3,M_4,M_5,M_6,M_7^0\). For \(k=1\), the genuine numeric
and physical bands in the [common reduction](../dirk14-m5-reverse-core-zero-pools/README.md)
and the dispatcher give
\[
 M_3\subset U_r+q\mathcal P_0,\quad
 M_4\subset U_r+q\mathcal P_1,\quad
 M_5=U_r+q\mathcal P_2,\quad
 M_6=U_r+q\mathcal P_3,\quad
 M_7^0=U_r+q\mathcal P_4.
\]
Either reflected or forward clock coordinates give the same
polynomial degrees. \(d=D_3\) is the nonzero **actual** reflected
cubic; it is not identified with \(q\). Call it invisible only
when \(d\in U_r\). In that case \(d\) spans \(U_r\), and actual
\(E_{10}=\operatorname{Ann}d=\operatorname{Ann}U_r\) by dimension.
In all cases use
\[
 \begin{split}
 E_8&=\mathcal P_7(c)\oplus U_f\oplus w\mathcal P_4(c),\\
 e_s&=G(c)+u_s+wS(c),\qquad G=xL_7'/56,\quad \deg S\le3 .
 \end{split}
\]
Here \(L_7\) is the shifted Legendre polynomial normalized at one.
Successive clock spaces \(B_j=\sum_{i=0}^{j-8}C^i E_8\) remain
**numerical** \(C\)-closures when compared with true grades. No
\(E_9=B_9\), global pointwise class algebra, or mature grade-eight
refund is taken from a different surplus rank. Where a leaf uses a
literal class algebra, it establishes that property in its own
invisible chart.

For \(z=2\), the genuine low head bands and the backward \(C\) shift
give \(f_4\le3,\ f_5\le4\). Strict pure growth and \(f_3=1\) give
\(2\le f_4<f_5\) and \(f_5=3\) or \(4\). If \(F_4=U_f\) it is
invariant of dimension two and the paid outgoing two-detector
Hermite rank test gives \(f_5\ge4\). Its scalar test uses anchored
\(p=x(x-a)(x-b)T\), \(\deg T\le1\), through the second physical
nonzero clock failure modulo \(U_f\). If its two primitive values
vanish, the primitive has double zeros at \(0,a,b\) but degree at
most five. Thus there is no missing unsaturated invariant chart.

## 2. All numerical \(q\) pools vanish

A numerical pool is the sum of **raw \(q_i\)** at a clock.
It is neither \(q=0\) nor a condition on \(b_i\). The common
reduction makes \(S=0\) here, fixes the ordinary numerical
Lobatto rule, and gives the eight-head support lower count.
Further stage-level support comes separately from each proof.

| Actual low ranks | Independent contradiction |
| --- | --- |
| \(F_4=U_f\), hence \(f_5=4\) | [Invariant zero-pool proof](../dirk14-m5-invariant-zero-pool-exclusion/README.md). Derives both true masks and the actual off-grid overlap, including the possible numerical terminal clock; uses the genuinely compensated first-five test. |
| \(F_4\ne U_f,\ f_5=4\) | The [structural zero-pool bridge](../dirk14-m5-escaping-zero-pool-class-bridge/README.md) removes \(f_4=3\) and visible \(d\), pays the exact masked classes, and the [escaping zero-pool proof](../dirk14-m5-escaping-zero-pool-exclusion/README.md) removes all their placements. This route does not use nonzero numerical \(q\) or the withdrawn second primitive. |
| \(f_5=3\) | [Unsaturated zero-pool proof](../dirk14-m5-unsaturated-zero-pool-exclusion/README.md). Re-earns the smaller true forward band and the actual reflected quotient before the exact fixed third and fifth tests. |

Thus the shared zero-pool hypothesis is exhausted without transferring
an individual sign or a grade condition from the nonzero-pool case.

## 3. Some numerical \(q\) pool is nonzero: saturated fifth

The [visible escaping proof](../dirk14-m5-one-reverse-two-forward-visible-escaping/README.md)
removes \(f_4=3\) without assuming visibility. Suppose first that
\(f_5=4\).

* **Invariant fourth.** The [visible invariant exit](../dirk14-m5-one-reverse-invariant-visible-exclusion/README.md)
  removes \(d\notin U_r\). For invisible \(d\), the proof of
  [literal class and affine multiplier geometry](../dirk14-m5-invariant-invisible-class-geometry/README.md)
  retains the one extra physical copy. Disjoint physical mask
  supports are [excluded](../dirk14-m5-invariant-invisible-disjoint-exclusion/README.md)
  for every affine ordinary multiplier \(B\) in \(bw\in U_r+qB\).
  In an actual overlap, [the zero-\(B\) proof](../dirk14-m5-invariant-invisible-zero-B-overlap-exclusion/README.md)
  treats both coincident ordinary clean and active-zero/marked
  positions. For \(B\ne0\), the [common-root cost](../dirk14-m5-invariant-invisible-common-root-cost/README.md)
  eliminates \(S(0)\ne0\) and forces \(S(0)=0,\ m=15-j,\ 1\le j\le3\),
  with \(j=\deg\gcd(G,S)\). The [common-origin](../dirk14-m5-invariant-invisible-overlap-common-origin/README.md)
  and [inside degree-two](../dirk14-m5-invariant-invisible-overlap-inside-two/README.md)
  proofs close \(j=1\) and \(j=2\) at the common proper clock.
  The two remaining outside/degree-three pockets have the same
  four paid ordinary contacts and are discharged by the
  [two-head common-clock norm](../dirk14-m5-invariant-invisible-overlap-two-head-exclusion/README.md).
  No ordinary scalar value is assigned to their silent fourth.

* **Escaping fourth.** The [visible escaping proof](../dirk14-m5-one-reverse-two-forward-visible-escaping/README.md)
  excludes visible \(d\) at this fifth rank. The
  [invisible pole geometry](../dirk14-m5-one-reverse-two-forward-invisible-pole/README.md)
  itself supplies the matched \(M_4/U_r\) factor \(L\propto x-\tau\),
  eight positive **ordinary class** pools and the actual reverse-last
  order. The [early](../dirk14-m5-invisible-early-pole-exclusion/README.md),
  [middle](../dirk14-m5-invisible-middle-pole-exclusion/README.md)
  and [later](../dirk14-m5-invisible-later-pole-exclusion/README.md)
  tests force both complementary classes strictly past sixth
  weighted proper clean. The [first-five test](../dirk14-m5-invisible-very-late-first-five/README.md)
  leaves no earlier head before fifth. The true quartic reflected
  error caps the number between fifth and sixth at four. Its
  [zero](../dirk14-m5-invisible-through-sixth-no-head/README.md),
  [one](../dirk14-m5-invisible-between-one-exclusion/README.md) and
  [two/three](../dirk14-m5-invisible-between-two-three/README.md)
  possibilities are excluded separately. With four off-pole
  head classes, use the [two proved sections of the diagonal square](../dirk14-m5-invisible-between-four-diagonal/README.md)
  for the diagonal and the six actual evaluations. The
  [fixed-slope repair](../dirk14-m5-four-head-fixed-slope-repair/README.md)
  derives the affine first-five eigenrow without an extra primitive;
  it closes all exact resonances and both intercept cases. Its
  [generic matched complement](../dirk14-m5-four-head-generic-matched-repair/README.md)
  uses a paid next-clean advance in grade eight and the actual
  grade-nine commutator. These inputs cover the remaining four-head
  case; neither proof uses the superseded four-head determinant as
  a mathematical dependency.

## 4. Some numerical \(q\) pool is nonzero: unsaturated fifth

For \(f_5=3\), use the [actual eight-head theorem](../dirk14-m5-unsaturated-nonzero-pool-eight-heads/README.md).
It excludes the high terminal identity and visible \(d\), including
the coincident \(h/U_r\) label, and earns the exact actual class
geometry for the smaller pure bands. The affine-or-constant
reverse factor \(L\) is **not** assumed to match the forward pole.

The [true grade-eight debit](../dirk14-m5-unsaturated-invisible-grade-eight/README.md)
retains the additional signed direction \(\mathcal Z\). With it
the only possible tested chronologies have zero or four distinct
live dirty clock labels before the sixth proper weighted clean,
none before the fifth. The [zero-count endpoint](../dirk14-m5-unsaturated-no-head-through-sixth-exclusion/README.md)
excludes the scalar monomials and all fixed spectral ratios by the
genuine first later dirty row. The [four-label endpoint](../dirk14-m5-unsaturated-four-label-exclusion/README.md)
covers separately four off-pole labels and a prefix containing the
pole. It uses the paid fifth-clean grade-nine read, the homogeneous
pole equation, and the actual first-three forward law only when
the four-head forward cut earns it. Its exact resonance and infinity
checks retain all allowed affine factors, not just the matched one.
This exhausts the unsaturated branch without spending the saturated
grade-eight space.

## 5. Withdrawn contact, replay and scope

The [grade audit](../dirk14-m5-unsaturated-invisible-grade-eight/AUDIT.md)
states the precise historical failure: a raw zero of \(A(C^2\Theta)\)
does not imply \(J[x^2Q](\alpha)=0\); there is a grade-eight scalar
\(H_8(\alpha)\) coefficient. In particular the old \(D_1=D_0\)
and subsequent rank-50 **tableau** shortcut are not invoked. The
old full-exit manuscript and its superseded dispatcher are absent
from this restoration. The exact pinned helper in the fixed-slope
repair contains only the old fixed Lobatto arithmetic definitions,
not the old verification body.

`bash replay.sh standard` checks all packet bytes and reruns
the standard-library exact tests, including the large finite
four-label census. `bash replay.sh flint` runs the independent
python-flint arithmetic, including the complete characteristic-zero
norm replacing the unavailable Singular executable. Use
`bash replay.sh all` for both suites. These arithmetic replays can
take several minutes; there is no compiler in either path. The
old receipts are unmodified. The true graded and chronological
transfers above are written mathematics, supported by exact
arithmetic and stock Lean scalar lemmas, not a whole-tableau Lean
lower bound.

Together §§2–4 exclude every actual original \(M_5\) cell with
\((k,z)=(1,2)\). This join says nothing about the same core dimensions
in original \(M_6\), which has a different true fifth reverse flag
and an extra actual \(E_8\) direction.
