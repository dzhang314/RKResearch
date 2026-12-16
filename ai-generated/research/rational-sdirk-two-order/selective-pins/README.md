# Selective Newton pivots: a smaller all-ring SDIRK fallback

**Scope.** For positive order \(p\), over a nonzero commutative ring \(R\) with \(p!\) a unit, there is an exact ordinary-order-\(p\) strict SDIRK tableau of diagonal \(1\) using at most \(3p^2/8+O(p)\) stages. Over every such field or commutative semilocal ring the same argument gives \(p^2/4+O(p)\), with no additional residue-field size condition. This improves the universal-diagonal-one fallback. It neither preserves an arbitrary prescribed nonunit diagonal nor removes the \(1/8\) schedule's small-prime restriction. No real small-order record is asserted.

## Exact selective-pivot lemma

Let a chronological block of physical stages have \(r>a\) distinct clock groups over \(R\), with unit pairwise differences, and weights \(w_i\), which need not individually be units. Each group occupies consecutive physical rows. Its last \(a\) groups (all after the free rows), latest first, are \(\eta_1,\ldots,\eta_a\). Put \(P_j(X)=\prod_{k=1}^j(X-\eta_k)\) and \(W_j=(w_iP_j(c_i))_i\). Assume \(1,\ldots,a\) are units. The only needed strict adjoints are
\[
                  W_j S=-W_{j+1}/(j+1),\qquad 0\le j<a .
\]
They have a strictly lower triangular solution with taps only into later pin groups whenever the physical weights in each pin block generate the unit ideal. For each such block choose a supported column \(v_k\) with \(\sum_i w_i(v_k)_i=1\). For a donor at a free clock, use all \(a\) pin blocks as receivers; for a donor at \(\eta_k\), use exactly the \(k-1\) later pins. In either case, write \(l\) for the number of receivers. Solve the first \(l\) displayed equations for the \(l\) aggregate coefficients of their \(v_k\)'s by the evaluation matrix of the monic basis \(P_0,\ldots,P_{l-1}\) at those \(l\) unit-separated pins. All other entries are zero. For a pinned donor the remaining equations vanish on both sides by the roots of \(P_j,P_{j+1}\). Thus zero or nonunit free-head weights are harmless.

This condition is also necessary if in every residue field at least \(a\) numerical clocks have nonzero individual weights. For any \(j<a\), reduce the equation modulo a maximal ideal and take the last physical nonzero entry of \(W_j\), which exists by the census. Strictness makes \((W_jS)_i=0\) there, so its clock must be the new root \(\eta_{j+1}\). Thus the weights in that block are not all in the maximal ideal, for every maximal ideal, and generate \(R\). For the quadratures used below the census follows already for the pooled weights: the size-\(a\) moment matrix is an invertible paid Hilbert matrix (it only uses moments through \(2a-2<t\)), and a weighted evaluation at fewer than \(a\) distinct sites cannot have that rank.

The old-feed moment correction also needs only the last \(a\) pin blocks. The \(a\) columns \(v_k\) have \(L_{X^j}v_k=\eta_k^j\) for \(j<a\), so they supply a right inverse by a single unit Vandermonde. This is a physical row identity, not a projected higher-tree assertion.

## The two-order construction and count

For a lift to order \(t\ge3\) from order at least \(t-2\), let \(d=\lfloor(t-1)/2\rfloor\) and \(a=t-d-1\). Use the original paid Hilbert decoder through \(d\), without any extra samples: \(2d-1\le t-2\). Use \(t+1\) scalar sites \(\eta_k=2-2k\), \(1\le k\le t+1\), with the first \(a\) placed last in reverse ladder order. Every difference is \(\pm2(k-j)\), a unit since \(2\) and \(\lvert k-j\rvert\le t\) divide \(p!\). Set the scalar moments through degree \(t-1\) to \(1/(j+1)\) and the degree-\(t\) moment to an assigned \(\mu\). The \((t+1)\)-site Vandermonde determines weights with no \(t+1\) division.

For the all-ring case take \(\mu=0\). Give each free site one quadrature row, and each pin two rows of weights \(1,\beta_k-1\). Only those \(a\) duplicate rows are needed. For a field, give every site just one row. Each pinned weight depends affinely on \(\mu\) with unit slope (the leading coefficient of its cardinal polynomial). Avoid at most \(a\) bad values for those pins and, when \(t+1\) is a unit, the one value \(1/(t+1)\). A paid residue field has at least \(p+1\) elements if finite, so this leaves a choice; no non-pinned weight value needs to be avoided. Over a semilocal ring, choose in each residue field and lift by the Chinese remainder theorem.

Use the selective adjoints with \(B=I+S\). In the original reflected two-order proof only \(L_{X^j}B=L_{G(X^j)}\) for \(j<a\) is used. The same action \(G P_j=P_j-P_{j+1}/(j+1)\), truncated to those indices, gives \(h_j=J^*(X^j)-G(X^j)\) with \(h_0=0\), \(\deg h_j\le j-1\). The second leading cancellation uses just \(\eta_1,\ldots,\eta_a\). The genuine feed \(U_0=(T_{\rm ev}J-BT_{\rm ev}){\cal D}\) is corrected on the pin right inverse to satisfy \(L_{X^j}U=\mathbf b_0^{\mathsf T}\operatorname{diag}(h_j(\mathbf c_0))\). Its defect annihilates the actual old low columns by ordinary order \(t-2\), so the corrected full primitive supplies the correct new profiles through tree size \(d+1\).

For a higher child of size \(m>d\), the other root-child sizes sum to \(j<a\), since \(2(d+1)+1>t\). The old-feed term uses order \(m+j-1\le t-2\). The new adjoint term adds at most \(j+1\) leaves to that high child, producing actual trees of total size at most \(t\) with smaller largest root-child size than \(m\). The unchanged ordinary induction therefore reads \(m I((h_j+G(X^j))X^{m-1})=1/(m+j+1)\). It uses no other Newton equations, no nonunit inversion, and no extra assertion about a stage with zero output weight. The next cleared bush is \((t+1)\mu=1\), which fails: \(\mu=0\) in the split construction, or the chosen residue guards in the unsplit construction (automatic where the next size vanishes). All denominators used in the lift divide \(p!\).

Use the exact order-one seed \(A=b=[1]\), or the two-stage order-two seed of diagonal one, lower entry \(-1\), and weights \((1/2,1/2)\). Iterate by two in the desired parity. When \(t=2n+1\) or \(2n\), one has \(a=n\), so the increments are \(t+1+n\) or \(t+1\). Exact resulting counts are:

| Target | All rings, split just the pins | Paid fields/semilocal, unsplit |
|---|---:|---:|
| \(p=2N+1\) | \(1+(3N^2+7N)/2\) | \(1+N^2+3N\) |
| \(p=2N\) | \((3N^2+5N-4)/2\) | \(N^2+2N-1\) |

This reuses the [scalar adjoint](../TWO-ORDER-NEWTON-TAIL.md#exact-high-degree-action) and [actual large-child induction](../TWO-ORDER-NEWTON-TAIL.md#exact-old-to-new-feed-and-ordinary-order), restricting to the first \(a\) equations as in the [written extra-clock construction](../higher-orders/FAMILIES-AND-COUNTS.md#one-extra-clock-improves-the-paid-field-size-cutoff). There is no moving-cohort assumption, full Newton basis unit requirement, or Lean extension claim.

## Bounded exact check

Run `python3 replay.py`. The [exact replay](replay.py), SHA-256 **c00dc8ef06ade92d9a1bf0f67708136a768b0ccaa5b01d6347680b6a0c4c5c50**, verifies all selected physical adjoints, exact chronological row sums and diagonals, ordinary conditions by independent unnormalized rooted-tree evaluation, and the failed next bush after each lift. The replay checks 13 roles and 5,003 cleared ordinary identities. Includes unsplit \(\mathbb F_5\) at order four, \(\mathbb F_7\) at six, and \(\mathbb F_{11}\) at nine and ten, with possibly zero free-head weights. Split examples over \(\mathbb Z/169\) and \(\mathbb Z/289\) have actual nonunit pinned quadrature totals before adding the unit row.

## Local versus global units at order four

**Exact scope.** In the unsplit diagonal-one selective lift from order two to order four, take the published literal clocks \(0,-2,-4,-6,-8\) and the two actual pins \(0,-2\). Over \(R=\mathbb Z[1/4!]=\mathbb Z[1/6]\), no choice of the free fourth moment makes both pinned quadrature coefficients units. The elementary obstruction already precedes the next-bush test. It is not an obstruction to arbitrary order-four tableaux, different free clocks, split pins, or any asymptotic bound over \(R\).

Let \(\Lambda(X^j)=1/(j+1)\) for \(0\le j<4\) and \(\Lambda(X^4)=\mu\). At \(x=0,-2\) the cardinal denominators are respectively \(384,-96\), both units. With \(B=(X+4)(X+6)(X+8)=X^3+18X^2+104X+192\), the cardinal numerators are
\[
 \Lambda((X+2)B)=\mu+1907/3,\qquad
 \Lambda(XB)=\mu+811/6 .
\]
Thus the two prescribed pivot units would be units of difference \(1001/2\). The units of \(R\) are exactly \(\pm 2^i3^j\) for integer \(i,j\).

**Signed unit proof.** Suppose \(x-y=1001/2\) for two such units. Remove their common minimum valuations at 2 and 3. The two resulting signed integers have coprime absolute values, with prime support in \(\{2,3\}\), and their absolute difference is \(1001\cdot2^a3^b\) for \(a,b\ge0\). Here \(a=0\) if one integer is even, and \(b=0\) if one is divisible by 3. If both absolute values are one, their difference is at most two. Otherwise the coprime absolute values fall in these cases; the signed difference allows the positive sum as well as the absolute difference.

- **One is one and the other uses both primes.** Here \(a=b=0\), so the other absolute value is \(1000\) or \(1002\), neither 2,3-smooth.
- **One is one, the other is \(2^i\).** It must be the difference \(2^i-1\), since \(-1\) is not a power of \(2\) modulo \(7\) (the order is three). Its vanishing modulo \(7,11,13\) forces \(i\) to be a multiple of \(\operatorname{lcm}(3,10,12)=60\). Then \(5\mid 2^i-1\), impossible.
- **One is one, the other is \(3^j\).** It must be \(3^j-1\), since the order of \(3\) modulo \(13\) is odd. Modulo \(11\) the order is five; hence \(11^2\mid 3^5-1\mid 3^j-1\), but the required difference has \(11\)-valuation one.
- **The absolute values are \(2^i,3^j\), \(i,j>0\).** Here \(a=b=0\). A sum of \(1001\) would give \(i\equiv8j+5\bmod10\) from \(3\equiv2^8\bmod11\), and \(i\equiv4j+6\bmod12\) from \(3\equiv2^4\bmod13\): odd and even. For a difference these congruences instead give \(i\) even and in fact \(4\mid i\). Modulo \(8\) the only orientation is \(3^j-2^i=1001\) with \(j\) even. Then
  \((3^{j/2}-2^{i/2})(3^{j/2}+2^{i/2})=1001\).
  The positive factor pairs are \((1,1001),(7,143),(11,91),(13,77)\); their half-sums \(501,75,51,45\) are not powers of \(3\).

**Local feasibility and a genuine alternative.** Every residue field has at least five elements. The two affine pin numerators and \(5\mu-1\) omit at most three values of \(\mu\) (the last omits none in characteristic five). Thus every residue field, every \(\mathbb Z_q\) for prime \(q>4\), and every finite set of residue fields by CRT admits the same literal ladder and its exact next-bush test. Those choices cannot all come from one global \(\mu\) in \(R\). The obstruction is not intrinsic to the two pins: keep \(0,-2\), take three free clocks \(1,1/4,-1/2\), and take \(\mu=0\). Their differences are units; the two pin weights are \(-3/2,-1/81\) and \(5\mu-1=-1\). Thus even the same selective gates can work with different free clocks.
