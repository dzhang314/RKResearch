# A numerical-order sign test for the nine-clock singleton chart

**Scope.** This is a necessary condition for a fifteen-stage strict SDIRK tableau of order at least ten with exactly one zero quadratic stage defect and nine distinct abscissae among its other fourteen stages. It makes no sign assumption on the dirty-stage weights and is not a chronologically sufficient test. In particular, it does not exclude a zero defect at physical row nine. The unrestricted real interval remains 15–17.

The argument works over the reals or any ordered field. In an ordered field, use its ordered real closure for the Gauss nodes and for counting the real roots of the polynomial \(Q\) below. This does not change the order of the actual stage coefficients or require the auxiliary roots to lie in the original field.

## Five doubled labels and four single labels

Use the [singleton feasibility reduction](../sdirk-ten-fifteen-singleton-feasibility/README.md), and retain its original clock coordinate \(c\) and residual coordinate \(z=g\). Nine distinct dirty abscissae imply five doubled labels and four single ones. In the reduced second equation \(S(c)+zD(c)=0\), the five doubled labels are exactly the simple zeros of \(D\). Since \(\deg D\le5\), one has \(\deg D=5\) and \(D\mid S\). Thus the second equation factors as
\[
                    D(c)\,[z+Q(c)]=0,\qquad Q\coloneqq S/D,\qquad\deg Q\le2 .
\tag{1}
\]
No single label is a zero of \(D\); on single labels \(z=-Q(c)\). A quadratic defect of zero remains separate, even if its clean abscissa equals a dirty abscissa.

## A sign alternation that needs no stage permutation

Order the **nine numerical labels** \(\theta_1<\cdots<\theta_9\) and set
\[
          K_9(X)\coloneqq\prod_{j=1}^9(X-\theta_j),\qquad
          w_j\coloneqq\sum_{\{i:c_i=\theta_j\}} b_i g_i .
\tag{2}
\]
The clean term, if present, is zero. The paid conditions \(b^\top C^k\mathbf g=0\) for \(0\le k\le7\) put \((w_j)\) in the one-dimensional Vandermonde kernel. This kernel is spanned by \((1/K_9'(\theta_j))\), as is seen by comparing coefficients of degree eight in Lagrange interpolation. Because each single label contributes one nonzero product \(b_i g_i\), the scaling is nonzero. Thus
\[
                        w_j=\lambda/K_9'(\theta_j),\quad \lambda\ne0 ,
\tag{3}
\]
and the signed sums alternate in **numerical** order. At a single label this is the sign of its actual \(b_i g_i\). At a doubled label the alternation determines only the sign of the sum, not the sign of either individual product.

There is a further necessary parity test. Let \(\alpha_1<\cdots<\alpha_4\) be the four Gauss nodes other than the clean node \(a\), in numerical order. The singleton reduction gives
\[
           S(\alpha_j)=\rho(\alpha_j),\qquad
           \omega_{\alpha_j}\rho(\alpha_j)
             =\mu^\circ(\rho^2)/r'(\alpha_j).
\tag{4}
\]
The Gauss masses and the squared norm are strictly positive. Thus \(D Q=S\) alternates sign at these four nodes. Neither \(D\) nor \(Q\) vanishes at a Gauss endpoint. In each of the three open Gauss gaps, the number of doubled labels plus the real roots of \(Q\), counted with multiplicity, is odd. In particular at least one gap has an odd number of doubled labels: a quadratic cannot supply all three flips.

## Reading the first three physical rows into the test

If the first three physical rows are all at single dirty labels, the genuine chronology tests fix the three values of \(Q\), hence \(Q\) itself. For a star opening the normalized residuals on normalized abscissae \(0,u,2-u\) are \(1,\kappa(u),\kappa(u)\), with \(\kappa(X)=1+2X-X^2\). The scaled graph \(Z=-2Q(\gamma(1+X))/\gamma^2\) is therefore exactly the quadratic \(\kappa(X)\). Its two zero clocks in the original variable are \(\gamma(2\pm\sqrt2)\). No sorting of the physical rows has been assumed, and no choice of a physical permutation is needed for the parity check.

The following are the **required parities of the counts of doubled labels** in the three retained Gauss gaps, for that star and those three single labels. Number \(a\) among the original five Gauss nodes increasingly:

| Clean node \(a\) | First gap | Second gap | Third gap |
|---|---|---|---|
| 1 | odd | odd | odd |
| 2 | odd | odd | odd |
| 3 | even | even | odd |
| 4 | even | even | odd |
| 5 | even | odd | odd |

For an arithmetic opening, the same rule applies with \(Q\) obtained by three-point interpolation of the actual arithmetic residuals instead. If a first-three label is doubled, do **not** identify its residual with \(-Q(c)\); only the general tests (3)–(4) remain available without further information.

For the reversed test use the genuine weighted transpose in reversed physical order. Its clocks are \(1-c_i\), its quadratic defects are \(g_i/(g_{15}/g_1)\), and the Gauss nodes are reflected. This is not a free stage permutation.


## Independent exact replay

The checker derives the ordered Gauss nodes from the centered
Legendre equation: the centered node is zero and the four
remaining nodes have squared centered coordinate
\((35\pm2\sqrt{70})/63\). It computes each half-weight directly
by integrating its Lagrange cardinal on the centered interval
\([-1,1]\) and dividing by four. Exact rational enclosures then
locate the two star roots relative to the retained gaps. This
recomputes the parity table without using the original
decimal node brackets or half-weight formulas.

In clean-node order, the two star roots land respectively:
both to the left; both in gap 1; in gaps 1 and 2; in gaps 1
and 2; and to the left and in gap 1. Two roots in the same
gap contribute even parity.

The input theorem is pinned at SOURCE-REVISION. The commands use
only standard Python and the repository's versioned verifier.

~~~sh
sha256sum -c SHA256SUMS
python3 -B check.py | diff - exact-replay.log
RK_M5_INPUT_ROOTS=/path/to/pinned/ai-generated/research \
  python3 /path/to/pinned/ai-generated/tools/verify-inputs-v1.py .
~~~

This is an exact arithmetic check of a sign test, not a new
case closure or a Lean proof.
