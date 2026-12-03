# Real DIRK14: both true headed-carrier banks must meet their carrier within five detections

**Scope.** Original real ordinary lower triangular width-19 RK of order 14, full \(E_{11}\), actual \(M_6\) gain, \(k=z=2\), live numerical \(q,bw\), twelve actual head labels, escaping fourth, unique proper formal \(a\) headed, and genuine headed second reverse clock \(\theta\ne0,a\). In **each** original compensated orientation of the [early-carrier theorem](../dirk14-m6-two-two-live-bw-twelve-head-headed-formal-early-headed-carrier/README.md), one of the first five distinct nonzero \(\beta\)-weighted detections is the original \(\theta\). Consequently the entire **genuinely headed unit** \(\theta=1\) slice is impossible, because the inverse orientation cannot count its numeric zero among any nonzero detections. This includes still-open forward one-copy, nonzero amplitude, and fourth entrance alternatives without assuming their actual diagonals. A properly headed nonzero \(\theta\) with actual early detections in both banks, the genuinely headed numeric origin, all other head counts/invariant fourth cases, and an unrestricted width bound remain open.

## 1. Apply the actual fifth scalar equations in one bank

Suppose, in one orientation, all its first five distinct nonzero weighted detections miss the carrier. The [actual forward/inverse fifth-read proof](../dirk14-m6-two-two-live-bw-twelve-head-headed-five-exterior-reads/README.md) gives the true third, fourth and fifth zero diagonals from the paid \(F_7\) or \(M_7^0\) flags and original causality. Thus all five actual normalized clocks \(1,x,y,u,w\) and the true first-four measured ratios have the necessary forms proved there. Repeat copies in either signed class do not redefine a distinct detection. At a possible formal mark the true physical amplitude is used for the universal clock/ratio law, not replaced by the ordinary rational law.

The [marked four-read interval certificate](../dirk14-m6-two-two-live-bw-twelve-head-headed-formal-marked-poles-bilateral/README.md) encloses every necessary \((x,t)\) pair for the first four, where \(t\) is the absolute first clock. It covers all four positions of a mark and the unmarked family, for all six fixed proper embeddings \(a_*\); the unmarked scale bounds are the actual five-root scale tests and not guesses from numerical centers. In particular it guarantees the real nonzero slope for the affine denominator in each box. Use two indices \(i,j\) that are not marked, with \(z_i,z_j\) from \(1,x,y,u\), and true measured ratios \(V_i,V_j\) to the first. The regular profile has \(H_i=F(tz_i)/V_i\) a nonzero multiple of the oriented \(g(tz_i)\) (or of \(g(1-tz_i)\)), with \(F(X)=D(X)/(X-a_*)\). Thus the actual pole is enclosed by the formula
\[
              \alpha=t\frac{z_iH_j-z_jH_i}{H_j-H_i}.
\]
Nothing is assumed about the location of this pole relative to the physically headed carrier.

At the actual fifth \(w\), write \(r=w/y\) and \(\zeta=x+1/x\). The true undivided [reciprocal fifth cubic](../dirk14-m6-two-two-live-bw-twelve-head-nonformal-shared-fifth-inverse-cubic/README.md), paid by the original fifth-read theorem, has \(r\) as a root. Its leading coefficient is allowed to drop in general; this replay checks nonzero leading coefficient **on every one** of the already complete first-four real necessary boxes. There is no degree escape at the specialized first four.

There are exactly two fifth-read choices:

* If none of the first four was marked and the fifth is the formal mark, then \(r=a_*/(t y)\). We evaluate the entire cubic at this exact expression, with all denominators protected. No rational value is imposed at the mark.
* Otherwise the fifth is ordinary. For every possible real cubic root, with \(w=y r\), use the actual low equation
  \[
  I p_5(w)=\chi_2(w) I p_3(1)
                     \frac{R_w/\beta_w}{R_1/\beta_1},\qquad
      \chi_2=\psi-u(\phi-y).
  \]
  On the actual ordinary fifth the ratio on the right is \(V_i F(tw)(t z_i-\alpha)/[F(tz_i)(t w-\alpha)]\), from the true off-carrier regular profile and the same first-four unmarked raw \(i\). We do **not** use either inverse expression as an extra finiteness assumption; we check only the undivided necessary equality
  \[
       I p_5(w)(t w-\alpha)F(tz_i)
          =\chi_2(w)I p_3(1)\,V_i F(tw)(t z_i-\alpha).
       \tag{1}
  \]
  In particular no \(\chi_2\) denominator, fourth/fifth long-grade output, numerical clock ordering, or another bank's scalar equations are used.

## 2. Exact root coverage and consequences

The standard Arb and direct rational Taylor–Rouché replays each reconstruct all first-four necessary boxes from their pinned parent. For each of its 368 boxes they verify three disjoint cubic root disks of radius \(10^{-30}\) around independent proposed centers, covering the full degree with a nonzero leading coefficient. Every nonreal-centered disk avoids the real line, and uniqueness and conjugation certify each real-centered root as real. Coefficients are interval polynomials at the actual uncertain \(x\), not frozen at a center. The forward-anchor fixed proper clock \(a_*\) remains in its certified bracket throughout interpolation of \(F\). The two exact backends then certify a nonzero residual for every required fixed-marked expression and every real ordinary fifth test (1). No prospective collision or sign is removed by a numerical guess. The complete receipt is:

| Fixed embedding | Four-read boxes | Fixed marked fifth tests | Real ordinary fifth tests |
|---:|---:|---:|---:|
| 1 | 72 | 26 | 188 |
| 2 | 66 | 26 | 166 |
| 3 | 76 | 30 | 176 |
| 4 | 50 | 22 | 130 |
| 5 | 60 | 26 | 156 |
| 6 | 44 | 30 | 108 |
| Total | 368 | 160 | 924 |

The count records necessary scalar possibilities only, not candidate physical tableaux. In a bank missing the carrier through the fifth, its true fifth must belong to one of the just excluded possibilities. Thus each actual bank must see the carrier within five. At \(\theta=1\), inverse \(1-c\) makes that carrier identically zero as a numerical label; it cannot occur in a list of distinct nonzero weighted detections. This excludes the entire original headed unit within the exact assumptions above. No additional real interval or stage bound follows for the remaining proper headed and headed-origin charts.

## 3. Reproduction

Both modes preverify the three direct source manifests and rerun all upstream four-read interval proof gates. The rational direct mode has no FLINT requirement. The standard version uses the local Python FLINT installation. No compiler, unknown reduction to a finite field, or approximate solver is part of the accepted proof.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
