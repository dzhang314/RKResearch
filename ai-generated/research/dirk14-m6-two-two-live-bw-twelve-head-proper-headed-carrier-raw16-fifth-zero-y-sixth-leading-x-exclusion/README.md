# Real DIRK14: all leading-degree drops of the prior fifth projection are impossible

**Scope.** Original real width-19 ordinary lower triangular order-14 RK; full \(E_{11}\), actual \(M_6(2,2)\) with live numerical \(q,bw\) pools, escaping fourth, twelve heads, unique proper formal headed mark, proper shared headed carrier and actual retained inverse root at raw16. In addition require exactly the original sixth-chart guards \(A_{13,13}=A_{15,13}=0\). Raw12 is the actual next new exterior with unrestricted diagonal. In this chart the prior fifth projection \(F(x,\omega)\) of bidegree \((14,8)\) has \(\operatorname{lc}_\omega F(x,\omega)\ne0\). This excludes its whole leading-drop slice, **not** the generic eighth-degree fifth projection and not all of width 19.

## 1. True earlier equations and the exact exceptional towers

Use the [previous true two-zero fifth projection](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-fifth-zero-y-zero-sixth-leading-degeneracy-exclusion/README.md#1-the-possible-loss-of-degree-is-an-actual-joint-vanishing). Its earlier equation \(F=0\) uses the actual original fifth ratios and fourth-clock substitution. It does not assume anything about raw12 diagonal. As ordinary integer polynomials up to nonzero rational scale, its coefficient of \(\omega^8\) is
\[
  (x+1)(3x-1)(x^2-3x+1)^2(x^3-4x^2+6x-5)(3x^4-11x^3+6x^2-3x+1).
\]
This identity is checked from the genuine earlier scalar expression in both modes, with exact removal of the already forbidden \(\omega^2x^2(x+1)\) numerator factor in constructing \(F\). The original nonzero-label calibration guards \(x\ne-1\); the other four factors are retained literally. Each is irreducible over \(\mathbb Q\). For any \(\alpha\) root of them, specialize \(F\) in \(\mathbb Q[\alpha][\omega]\) using the original padded input before choosing an \(\omega\). The actual specialized degrees are respectively \(7,5,7,7\) in the displayed factor order after omitting \(x+1\). Since the earlier literal fourth diagonal gives \(1+\omega\ne0\), remove \((1+\omega)^2\) in the golden-quadratic case only. The residual polynomial in \(\omega\) is irreducible in each of the four original \(x\) fields, with degree respectively \(7,3,7,7\). All these field and leading/deletion assertions are replayed exactly in characteristic zero.

## 2. A two-level tame place for each actual tower

The [two genuine sixth primitives](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-fifth-zero-y-sixth-primitive-differences/README.md) supply the three necessary polynomial identities of degrees at most \(4,5,4\) at the actual new \(z\). Their coefficients are rational functions of the same true \((x,\omega)\) and physically guarded earlier amplitudes/gaps. No ratio is inverted at \(z\) and the bound covers repeated roots or leading drops of the minor polynomials.

To rule out simultaneous zero in each tower, use a prime \(p>7\), \(\bar x,\bar\omega\in\mathbb F_p\) (explicit and different in the two modes):
\[
\begin{array}{c|c|c}
x\text{ factor} & \text{standard }(p,\bar x,\bar\omega)
                & \text{direct }(p,\bar x,\bar\omega)\\\hline
3x-1 &(37,25,24)&(41,14,2)\\
x^2-3x+1 &(41,8,1)&(59,27,43)\\
x^3-4x^2+6x-5 &(43,40,37)&(53,12,1)\\
3x^4-11x^3+6x^2-3x+1 &(67,61,3)&(89,41,85)
\end{array}
\]
The \(x\) factor has unit leading coefficient and the chosen residue is a simple root. By Hensel lifting the actual abstract \(x\) field embeds in \(\mathbb Q_p\); the image of \(x\) is integral. All coefficients of the monic residual \(\omega\) polynomial have \(\mathbb Z_p\)-integral image, since their rational denominators in the \(x\)-power basis are prime to \(p\). Its chosen \(\bar\omega\) is again a simple root, so a second Hensel lift embeds the actual \((x,\omega)\) field into \(\mathbb Q_p\). Irreducibility at each step makes the map injective. This does not claim that all real roots have the same residue. It certifies a single degree-preserving place of each original abstract field.

At each chosen place every denominator in reconstructing the true scalar minor inputs is a unit. In particular the original scalar guard and all active node gaps, the slope, \(H\), and the four earlier true ratios \(B_1,B_y,N,B_v\) are checked nonzero in the residue. The new polynomial division removes only the known monic earlier hull; no specializing \(z\) quantity must be invertible. All three minor polynomials retain the full degrees \(4,5,4\) and have constant joint gcd in the residue. If there were a monic common factor in characteristic zero, its coefficients would be integral under the chosen embedding, as it divides a primitive polynomial with unit leading coefficient (Gauss lemma for the valuation ring). Its reduction would remain monic of the same positive degree and divide the three residue polynomials, a contradiction. This excludes a common root for any real embedding of each actual tower, not just finite-field numerical candidates.

## Replay

Standard builds the prior projection by its scalar formula, uses cardinal reconstruction of the three new minor polynomials, and checks the first column of prime places. Direct independently derives the same projection from equality of the two measured \(B_v\) forms, uses Newton reconstruction and the alternative finite-difference kernels, and checks the second column. They both verify exact factor, degree, integrality and residue guards. This is a directed characteristic-zero obstruction with separately audited arithmetic, not native Lean.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
env -u PYTHONPATH bash replay.sh direct | diff -u replay.txt -
~~~
