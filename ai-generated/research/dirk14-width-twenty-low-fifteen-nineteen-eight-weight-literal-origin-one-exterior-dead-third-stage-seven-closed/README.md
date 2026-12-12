# A dead third proper debut cannot have its second live row at stage seven

**Theorem.** In the normalized real width-twenty DIRK14 seven-pair chart of ranks \((e_6,e_7,e_{11},e_{12})=(12,15,19,20)\), suppose there are eight ordinary nonzero weights, a weighted literal first class, and exactly one ordinarily weighted exterior singleton. If the third proper retained debut has zero sixth head, then the physical row of the second proper debut is not stage \(7\). The still-possible physical placement at stage \(8\), all-live branches, and unrestricted real stage bounds are not decided here.

## 1. Two conditions on the same four proper clocks

By the [calibrated dead-third theorem](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-dead-third-calibrated/README.md), the dead third debut is the physically weighted raw at stage \(9\). Let \(u,v,r,w\) be the original clocks of the first live, second live, dead third, and fourth proper debuts, respectively. None is zero and they are distinct. They are all roots of the ordinary proper-node hull \(W_\theta=J_7+\theta J_6\). Indeed with one weighted exterior singleton, the [physical class and chronology results](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-chronology-join/README.md) give no unweighted dirty pair; the five unweighted exterior singleton axes are precisely the removed mask. A retained proper debut is the first physical raw of an ordinary-weighted class. If the fourth raw itself is an unweighted helper, it still has the clock of its weighted peer. No assumption of nonzero physical output weight at the fourth raw is made.

If the second live raw is stage \(7\), the calibrated theorem forces its actual diagonal to be zero, and gives \(S(u/r,v/r)=0\). Here \(S\) is the degree-seven \(\texttt{diagonal}\) polynomial from the [late-ghost moment calculation](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-dead-third-late-ghost-norm/README.md). Define
\begin{equation}
 S^\#(u,v,r)\coloneqq r^7 S(u/r,v/r),\qquad
 \mathscr N(\theta)\coloneqq
       \prod_{\substack{i,j,k\in\{1,\ldots,7\}\\i,j,k\ {\rm distinct}}}
                       S^\#(r_i,r_j,r_k),
\tag{1}
\end{equation}
where \(r_i\) are the seven roots of \(W_\theta\), indexed with multiplicity for polynomial specialization. The homogeneous \(S^\#\) is a polynomial, with coordinate degrees at most \(4,3,6\). The symmetric norm is in \(\mathbb Z[1/6435][\theta]\); its degree is at most \(390\), since only one root can grow like \(\theta\) and each of the three role positions uses it in 30 terms. This is the separately proved bound for the \(S\)-norm, not the larger earlier three-factor norm. The actual stage-\(7\) placement supplies a zero of (1).

For the same ordered triple, with \(a=u/r,b=v/r\), the calibrated theorem supplies the degree-at-most-four polynomial
\begin{equation}
   Q_{a,b}(x)\coloneqq
 \frac{\mathcal R(x)}{x^5(x-1)^5(x-a)^3(x-b)^3},
\tag{2}
\end{equation}
whose numerator is the original division-free fourth scalar and marked equation. It vanishes at \(w/r\). Its two head values are obtained as the fixed primitive evaluations \(J_a(GR)\), \(J_b(GR)\) in that theorem, with both nonzero in the actual tableau. The chosen head scale is valid by the calibrated ratio. The formulas for (2) divide only by time-unit and proper-clock differences and the small fixed rational denominators of the primitive operations. In particular no inversion of a fourth-stage moment, its head, or a varying quartic coefficient is needed.

## 2. Degree and the place above 397

The [exact replay](replay.py) computes \(\overline{\mathscr N}\) at \(p=397\) by evaluating every prime-field parameter. For each value it factors the degree-seven hull, obtains its roots in a finite splitting field, verifies the factor reconstruction, and evaluates the homogeneous product on all 210 ordered roles. Repeated residue roots at sampled parameters are kept with their multiplicities, and any role with third clock zero is evaluated as a homogeneous polynomial, without dividing by that clock. The leading Jacobi coefficient is a unit. The degree cap at most \(390\) makes the evaluation data determine the reduced polynomial; both finite-difference interpolation and an independent finite-field power-sum interpolation give the same degree \(390\) and leading coefficient \(46\). Both also verify every input value against the interpolant, including the six values not required by the degree cap. The polynomial factors into exactly seven distinct irreducible factors, of degrees \(2,2,3,7,9,140,227\).

Since degree \(390\) is both the characteristic-zero upper bound and the achieved reduced degree, the corresponding characteristic-zero coefficient is a \(397\)-unit. Thus \(\theta\) is algebraic, and is integral at **every** place of its field extending the \(397\)-adic valuation: if it were nonintegral, the degree-\(390\) term would have strictly smaller valuation than all lower-degree terms, contrary to \(\mathscr N(\theta)=0\). Choose one such place and extend it to the field of actual clocks and, if needed, all tableau coefficients. This can be done over a transcendence basis followed by algebraic extension. The original proper clocks are integral because the \(397\)-unit leading coefficient of their integral hull makes it monic after a unit rescaling. The reduced parameter lies in one of the seven factor fields just described, up to its field isomorphism into the residue extension.

## 3. The unique ordered triple is in the factor field

For each irreducible factor \(f\) of \(\overline{\mathscr N}\), use \(k=\mathbb F_{397}[T]/(f)\) and the image \(t\) of \(T\). At all seven such points \(W_t\) has degree seven, square-free, with nonzero constant coefficient. Consequently all four original proper-clock residues are nonzero and pairwise distinct. In particular the actual \(r\) is a unit, the change to \(r\) clock units is valid at the place, and the normalized clock differences and powers in (2) are units. The replay checks these conditions at each actual reduced role, along with nonzero reductions of the two calibrated primitive evaluations. Those evaluations are computed by the same polynomial-integration formulas, not by imposing any new residue tableau hypotheses.

There is precisely one ordered triple of roots in an algebraic closure of \(k\) at which \(S^\#\) vanishes. To prove this, lift the seven simple roots of \(W_t\) as formal power series in the parameter increment \(Y\) for \(W_{t+Y}\) over the algebraic closure of \(k\), with all seven roots still indexed. Each vanishing role contributes at least one power of \(Y\) to the polynomial product (1); a nonvanishing role contributes none. But \(\overline{\mathscr N}\) has a simple root at \(t\), so the product vanishes to order exactly one. This proves the uniqueness of an **ordered** role, not merely a set of three indices. Frobenius fixes this ordered role, hence each of its three entries lies in the factor field \(k\). Consequently the enumeration of ordered triples of the linear roots of \(W_t\) in \(k\) covers the actual reduced role without any larger splitting field or search of field elements. The two modes check the linear roots either by factoring \(W_t\) in \(k\) or by first intersecting it with \(x^{|k|}-x\) using modular polynomial exponentiation.

## 4. The fourth label cannot occur

In each factor field, use that unique triple as \((\bar u,\bar v,\bar r)\). Divide \(W_t(\bar r x)\) by \((x-\bar u/\bar r)(x-\bar v/\bar r)(x-1)\), giving a remaining quartic. The actual residue \(w/r\) would be a root of that quartic because its clock is another proper label of the same ordinary hull. It would also be a root of the specialized \(Q_{\bar u/\bar r,\bar v/\bar r}\) from (2). The two modes check that these two quartics are coprime in every one of the seven factor fields. This also excludes common roots in any residue extension, with all factors retained, not only the possible linear fourth labels. The contradiction excludes the stage-\(7\) placement.

No part of this final finite-field screen imposes the late-ghost ingress on stage \(8\). It therefore gives no conclusion on that different dead-third placement.

## Replay

The checked modes include the full-degree and factor-field receipts, and use only polynomial operations in the seven specified factor fields for the residue contradiction.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
