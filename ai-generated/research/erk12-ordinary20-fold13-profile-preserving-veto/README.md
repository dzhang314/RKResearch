# No profile-preserving repair of the ordinary twenty-to-nineteen fold at stage 20

This result fixes the exact real 20-stage tableau in `erk12-f9-offmesh-interleaved-repeat-twelve`. Delete physical stage 20 into its equal-clock peer 13, summing the two output weights. Keep the positions of all surviving stages. We allow arbitrary real strict coefficients on those positions and arbitrary real output weights, imposing only that every surviving Butcher weight vector through tree size six remains what it was before deletion. The order-12 conditions are inconsistent with this premise. This is stronger than the separate affine compensation veto, but still does not cover repairs changing early profiles, the other repeated pair deletion, or general 19-stage tableaux.

## The weight freedom and true tableau coordinates

For actual trees all of whose root children have size at most five, the whole original weight profile is determined by the preserved profiles, since every child extension has size at most six. The folded output weights already satisfy these conditions through size twelve. The corresponding profile matrix has rank 18 on 19 coordinates (see the [separate original-profile rank replay](../erk12-ordinary20-compensated-pair-affine/README.md)). Thus the difference in any admissible output row is supported on the other equal-clock pair, old physical stages 16 and 17, with opposite coefficients.

Both repeated stages are truthful through child size five, and their common clock is fixed. A lower triangular shear on those two stages with row sums one preserves every order condition through twelve under \(A\mapsto SAS^{-1}\), \(b\mapsto bS^{-1}\). Indeed, in the induction on the actual rooted recurrence a root through order twelve has at most one child of size at least six. The remaining factors in the componentwise product are constant on the pair, so the mixed row commutes with that product. The shear leaves the stipulated low profiles unchanged. If the later output weight is nonzero, choose this shear so that it agrees with the folded value. Otherwise the later weight is zero and its mass is pooled into the earlier copy. These are the two cases checked below; in the second case the output-silent later stage is retained and all its genuinely causal taps remain free.

Use indices \(0,\ldots,9\) for the ten surviving suffix stages, where the remaining repeated pair is \(6,7\), with common clock \(c_*\). Its unchanged forward part has nine physical rows. Let \(D(x)\) be its exact quartic polynomial decoder, \(I_xD=\int_0^xD(u)\,du\), and write \(B\) for the strict suffix-to-suffix block. Each row's coefficients into the first nine positions are then exactly
\[
 I_{c_i}D-\sum_{j<i} B_{ij}D(c_j).
\]
This holds for the published row by its construction. It is forced for each replacement by the low-profile premise: the decoder is exact through tree size five and the true tree profiles through that size have rank nine on the nine forward rows. The forward rows themselves cannot change, because each such row sees a subset of this rank-nine prefix.

## The first-level constraints and the outer-unary pencil

Write \(F_t=(t!/|t|)\boldsymbol{\Phi}_t(A)\). Call a tree short-child if all its root children have size at most five. For a short-child \(t\) of size at least six put
\[
 h_t(X)=X^{|t|-1}-D(X)F_t^{\mathrm{forward}}.
\]
These rational polynomials vanish at \(0,1/4,1/2\). Their cumulative span dimensions at sizes \(6,\ldots,11\) are \(2,4,5,6,7,8\), with all ranks computed on the true forward vectors. In particular the cumulative span through size nine is \(K\mathbb R[X]_{\le5}\), where \(K=X(X-1/4)(X-1/2)\).

Consider a host tree with one such large short-child \(t\) and other root children of total size \(r\le11-|t|\). Its suffix weight vector is exactly
\[
 |t|\,C^r\bigl(I_cD F_t^{\mathrm{forward}}+B h_t(c)\bigr).
\]
These first-level equations are affine in the 45 strict suffix coefficients. Their exact number of independent linear conditions is 32: for \(r=0,\ldots,5\) the required source spans have dimensions \(8,7,6,5,4,2\). Nonzero certified minors show full rank 32 in each weight normalization, even if the later repeated row is output-silent. In that case its seven unaffected coefficients are included among the remaining controls; both cases have 13 free parameters. The exact linear solve uses the known missing stage's original true short-child response, rather than an approximate residual.

Let \(q=b_{\mathrm{suffix}}B\). The \(r=0\) conditions restrict its first nine coordinates, as its last is zero. On those nine positions there are eight distinct labels, none a root of \(K\). The \(r=0\) space is \(K\mathbb R[X]_{\le7}\), so the only permissible change of \(q\) is a multiple of \(e_6^\mathsf T-e_7^\mathsf T\). This direction is realized by adding a suitable opposite pair of taps to a later live receiver, and that axis annihilates the value vector of every short-child source. Fix the scalar coordinate and use the remaining 12 parameters in the first-level nullspace at constant \(q\).

Now extend each of the above host trees by an outer unary root, within order twelve. The true equation is affine in the 12 parameters for fixed \(q\), since the host is one-level and the outer read is \(q\). At the special \(q_*\) with \(q_{*,6}/b_6=q_{*,7}/b_7\), or \(q_{*,7}=0\) if \(b_7=0\), write this linear system as
\[
 (A_0+\xi A_1)y=Y_0+\xi Y_1,
\]
where \(\xi\) measures the change from \(q_*\). There is no quadratic term in the right-hand side: the chosen axis changes only taps between equal donor clocks and therefore annihilates every \(h_t(c)\).

## Why the horizontal rank is at most eleven

When both pair weights are live, there are six independent perturbations balanced across receiving rows 6 and 7, with taps into their common first six donors. They do not change the first-level equations or \(q\). At \(q_*\) they also do not change the unary equations. Independently, shifting opposite taps from the two equal donor coordinates 6 and 7 in rows 8 and 9, balancing the shifts with their ordinary weights, is invisible in every unary equation. Thus \(\operatorname{rank}A_0\le5\). If \(b_7=0\), the seven arbitrary taps of receiving row 7 are invisible at \(q_*\), and the same independent later shift gives \(\operatorname{rank}A_0\le4\).

The full leading column span, including \(Y_1\), lies in the seven-dimensional space \(\mathcal U\) generated by the short-child values at the first seven donor clocks multiplied by \(c_*^r|t|\). Indeed the leading part evaluates a difference of two equal-clock receiving rows, and these rows can only see those seven earlier suffix donors. Their \(D(c)\) and \(I_cD\) terms cancel exactly. The output-silent case therefore gives \(\dim(\operatorname{im}A_0+\mathcal U)\le11\).

In the live case take a nonzero cardinal row \(\eta\) on the first seven donors killing the six-dimensional space \(K\mathbb R[X]_{\le5}\). For receiving rows \(7,8,9\) use the taps \(\lambda_i\eta/b_i\), with nonzero signed cardinal weights \(\lambda_i\) on their distinct clocks that kill \(1,X\). These taps are in the first-level nullspace: marks \(r=0,1\) vanish by the cardinal weights, and higher marks use only source sizes at most nine. They preserve \(q\) as well. Their actual \(A_0\) response is zero for \(r>0\), and for \(r=0\) is a scalar multiple of \(|t|\eta(h_t(c))\). It therefore lies in \(\mathcal U\). If this response is nonzero, it supplies a nonzero intersection. If it is zero, the taps give one additional independent null direction of \(A_0\): their combined \(b\)-weighted taps on receiving rows 6 and 7 do not vanish, unlike all earlier nulls. Either way the same dimension bound 11 follows.

## Certified contradiction on the original trees

Any solution would put \(Y_0\) in \(\operatorname{im}A_0+\mathcal U\), by the displayed pencil. The verifier evaluates the two genuine rooted-recursion levels on 1,060 original outer-unary trees and certifies rank at least 12 after adding \(Y_0\), in each weight normalization. It does so by explicit nonzero 12-by-12 augmented minors in the field of the published real root. A centered interval contraction refines the original certified root box before replay. No polynomial fitted to a numerical sample is used in the argument.

The separate `erk12-ordinary20-grade6-weight-rigidity` replay supplies the rank-18 short-child minor used at the start. Save the Python verifier next to this proof and set `RK_RESEARCH_DIR` to the canonical research tree. The verification is exact algebra with outward bounds for the real coefficients, not a Lean-native proof.

    sha256sum -c SHA256SUMS
    set -o pipefail
    python3 -B replay.py | cmp - replay.receipt.txt
