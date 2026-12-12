# The one-exterior prefix cannot have a dead first proper debut

In the normalized real width-twenty DIRK14 seven-pair chart with ranks \((e_6,e_7,e_{11},e_{12})=(12,15,19,20)\), assume eight ordinary nonzero weights, a weighted literal first class, and **one** ordinarily weighted exterior singleton.

The first proper retained base-live debut has nonzero sixth head. If the second or third such debut has zero sixth head, all five exterior ghosts precede that raw, which is physical stage \(8\) or \(9\), respectively. The raw's actual diagonal is zero, and its rescaled leading prefix trims to a genuine ordinary DIRK method of order seven with \(7\) or \(8\) stages, respectively. These latter cases are reductions, not exclusions. No unrestricted stage bound changes.

## 1. When a zero head is an ordinary weighted raw

With one weighted exterior singleton, all seven dirty pairs are weighted, each at just one of its actual two raws. The other five exterior raws are ghosts; their axes span the entire mask \(K=F_7^0\). The [physical mask flag](../dirk14-width-twenty-low-fifteen-nineteen-seven-pair-mask-prefix/README.md) gives \(U=F_6^0=\ker_K\alpha\), of rank four, and \(F_7=K+\mathbf h\mathcal P_1(C)\) for a true \(F_6\) head \(\mathbf h\). Every \(F_6\) value is zero at each actual ordinary-weighted raw. Each dirty pair has an earned nonzero \(F_6\) head difference; since its weighted member is head-zero, its genuinely unweighted helper has **nonzero** head. Thus a proper retained raw with zero head is physically weighted. It is not merely a raw belonging to a class whose other member is weighted. Since \(K\) also vanishes at all weighted raws, all \(F_7\) values vanish at this row.

The retained proper debuts are the earliest physical occurrences of the seven nonzero weighted classes, all distinct in numerical clock. The [three-root one-cut proof in the actual literal-origin chart](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-finite-parameter-spectrum/README.md#1-the-characteristic-zero-statements-that-will-be-specialized) forbids every pair completion strictly before the fourth proper debut, without requiring those first three heads live. Thus the literal prefix through the \(k\)-th proper debut, \(k\le3\), consists of the literal origin, one raw for each of its first \(k\) proper labels, and the exterior ghosts already present. The origin partner, if any, cannot be in that prefix.

## 2. A weighted debut pays a true order-seven prefix and an exact ghost tap

Let \(R\) be the physical row of an alleged dead \(k\)-th proper debut, with clock \(r\ne0\), and let \(A_{[R]}\) be its literal leading block. For each rooted tree \(t\) of order \(j\le7\), the pure discrepancy \(A\boldsymbol\Phi_t(A)-\mathbf c^{\odot j}/t!\) belongs to \(F_j\subset F_7\). It vanishes at \(R\). By actual triangularity and homogeneity of the rooted vectors, the rescaled tableau
\[
          \widehat A\coloneqq A_{[R]}/r,\qquad
          \widehat{\mathbf b}^{\mathsf T}\coloneqq
                 \mathbf e_R^{\mathsf T}A_{[R]}/r
\]
therefore has \(\widehat{\mathbf b}^{\mathsf T}\boldsymbol\Phi_t(\widehat A)=1/t!\) for every rooted tree through order seven. This is full rooted order seven, not just a statement about its scalar quadrature. Its final clock is \(1\) and its last weight equals its last diagonal. Rescaling is legitimate for negative as well as positive \(r\).

Also \(A U\subset F_7\) vanishes at \(R\). Its original scalar tap row on the five actual ghost coordinates, extended by zero at any ghosts still absent at \(R\), is therefore \(\kappa\alpha\) for a scalar \(\kappa\). If \(\kappa=0\), the row integrates exactly the degree-at-most-six polynomial
\[
                     x(x-r)\prod_{s\ {\rm earlier\ proper}}(x-s)^2
\]
whose input is zero on all non-ghost raws of this prefix and whose oriented integral is nonzero. Indeed on the open segment joining \(0,r\) the factor \(x(x-r)\) is negative, and all other factors are squares with only finitely many zeros. Exact integration uses the actual scalar degree-six primitive law at the weighted row. Hence \(\kappa\ne0\).

If \(U\) is invariant, the [invariant-mask result](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-invariant-mask-early-live/README.md) already forbids all three dead debuts. In particular the first two in this one-exterior setting are also forbidden by the same sign test with an extra squared factor at the single active mask clock of \(\alpha\), still of degree at most six. We henceforth consider noninvariant \(U\).

The exact low flag has
\[
       F_5=\ker_K(\alpha,\alpha C),\qquad
       F_4=\ker_K(\alpha,\alpha C,\alpha C^2),\qquad
       F_3=\ker_K(\alpha,\alpha C,\alpha C^2,\alpha C^3).
\tag{1}
\]
Indeed the one-step genuine inclusions \(F_j,CF_j\subset F_{j+1}\) put the spaces in the indicated kernels. The low ranks are \(3,2,1\). Noninvariance of \(U\) makes the first two \(\alpha\)-rows independent. Exactly two support clocks would make \(F_5\) invariant, contradicting \(F_5+CF_5=U\); exactly three would make \(F_4\) invariant, contradicting \(F_4+CF_4=F_5\). Thus \(\alpha\) has at least four distinct support clocks, and each stated kernel has the requisite rank by Vandermonde. In particular the last equality in (1) is on the physical five-axis mask.

As the actual tap \(\kappa\alpha\) vanishes on all later ghost axes, a later axis would leave exactly four earlier axes, supported at four distinct clocks, and one inactive later axis. Then the last kernel in (1) is exactly the inactive axis. But the genuine generator \(\mathbf g=A\mathbf c^{\odot2}-\mathbf c^{\odot3}/3\) of \(F_3\) is nonzero at the earliest physical nonzero clock \(c_i\): the true \(C(2)\) condition forces \(A_{ii}=c_i/2\) there and \(g_i=c_i^3/6\). This earliest nonzero raw precedes \(R\) if there are four earlier distinct supported ghost clocks. It is not the inactive later axis, a contradiction. Therefore all five ghosts precede \(R\).

## 3. Full prefix grade-five rank without clock assumptions

Let \(\boldsymbol\rho^{\mathsf T}\) annihilate the true \(E_5\) traced on the leading prefix. By (1) its ghost restriction has the form \(u\alpha+v\alpha C\). For any polynomial \(P\) vanishing at all non-ghost prefix clocks, with \(\deg P\le5\), the genuine \(C(7)\) primitives at \(R\) for \(P,xP\) and the actual tap \(\kappa\alpha\) imply
\[
          0=\kappa\boldsymbol\rho^{\mathsf T}P(\mathbf c)
                  =\int_0^r (u+v x)P(x)\,dx.
\tag{2}
\]
Here both inputs vanish on all those non-ghost raws, including \(R\)'s own diagonal, and the degrees on the right spend at most scalar degree six.

For \(k=1\) take \(P=x(x-r)(u+vx)\). For \(k=2\), with first proper label \(a\), take \(P=x(x-r)(x-a)^2(u+vx)\). Both are within degree five. The integrand in (2) has a fixed nonzero sign away from finitely many zeros on the oriented segment whenever \((u,v)\ne(0,0)\). Thus \(u=v=0\), without requiring any relation between the signs of the clocks or any distinctness of the ghost clocks.

For \(k=3\), let \(a,b\) be the earlier distinct proper labels, and take \(P=G,xG\) for \(G=x(x-r)(x-a)(x-b)\). The determinant of the two linear equations (2) is
\[
          \mathcal JG(r)\,\mathcal J(x^2G)(r)
                         -\mathcal J(xG)(r)^2,\qquad
                  \mathcal J P(y)=\int_0^y P(x)\,dx .
\]
It is nonzero by the [proper-root determinant norm](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-invariant-mask-early-live/README.md#3-a-forbidden-quadratic-place-for-every-root): vanishing of this determinant on any three distinct proper weighted labels gives a root of that norm and a forbidden quadratic place. The latter arithmetic obstruction needs only the ordinary grid once the determinant vanishes, not that this new mask be invariant. Hence \(u=v=0\) in this case as well.

All remaining entries of \(\boldsymbol\rho\) are at the distinct non-ghost clocks \(0\) and the \(k\) proper debuts. The ordinary scalar powers through degree \(k\le3\) are in \(E_5\), so Vandermonde forces those entries to vanish. Thus the prefix \(E_5\) is full. The scaled tableau has the same trace span, since scaling multiplies each rooted column by a nonzero scalar.

## 4. The terminal diagonal and remaining widths

For any order-seven tableau \((\widehat A,\widehat{\mathbf b})\), the row
\[
        \widehat{\mathbf b}^{\mathsf T}\widehat A
                  -\widehat{\mathbf b}^{\mathsf T}(I-\widehat C)
\]
annihilates its grade-five space. In fact for each rooted tree \(t\) of order \(j\le6\), its extension has factorial \((j+1)t!\), and the rooted sum with \([\bullet]\) has factorial \((j+1)t!/j\) and weight vector \(\widehat C\boldsymbol\Phi_t\). The three order identities therefore give the same value \(1/((j+1)t!)\) to each term of the row on that tree. The earned full grade-five rank makes the row zero. In its last coordinate, lower triangularity, the final clock \(1\), and stiff accuracy give exactly \((\widehat A_{RR})^2=0\). Thus the actual diagonal is zero, and the scaled prefix's last weight is zero. Its last stage can be removed without affecting any earlier rooted vector or any output, since no earlier row depends on it.

There were exactly \(6+k\) physical raws in the untrimmed prefix: five ghosts, the literal origin, and \(k\) proper raw debuts. After trimming there are \(5+k\). For \(k=1\), this contradicts the [native seven-stage DIRK floor](../../lean/evidence/reviewed-native-dirk-uniform/README.md), theorem RKResearch.HasOrder.dirk_order_seven_stages. Hence the first proper debut is live. For \(k=2,3\), the original weighted raw is physical stage \(8,9\), respectively, and the trimmed widths are \(7,8\). By the [all-debut chronology](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-chronology-join/README.md), the second nonorigin physically weighted raw cannot occur until all seven proper classes have debuted. Hence any such early-dead second or third debut is also the first nonorigin physically weighted raw. No contradiction at either of the latter widths is inferred.

## Replay

The source-only replay verifies the direct mathematical endpoint manifests and the native DIRK lower-bound source. It does not run Lean or a finite-field sweep.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
~~~
