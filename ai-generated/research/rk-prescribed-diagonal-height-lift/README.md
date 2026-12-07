# Inverse-free finite-height lifting to a prescribed common diagonal

Status: independently peer-audited exact algebraic proof and replay. This is a **profile replication theorem**, not a new ordinary-order existence bound. The earlier prescribed-common-diagonal theorem already gives exact order p whenever p! is a unit, with at most \(p(p+3)/2\) stages; that stronger order-only upper bound and the finite-radix ceiling are unchanged. Here we instead start with an arbitrary given RK matrix and preserve its chosen raw elementary weights, including infinitely many trees of bounded height, with no unit assumptions.

## 1. A layerwise lift of an arbitrary RK tableau

Let R be a nonzero commutative ring with identity, \(A\in R^{s\times s}\), \(b\in R^s\), and prescribe any \(\gamma\in R\). The original A need not be triangular. Tree height counts root-to-leaf edges, with the one-vertex tree of height zero. Fix a nonnegative integer H.

For each original stage i let \(\ell_i\) be its shortest directed path length to a stage with nonzero output weight, with an edge \(j\to i\) whenever \(a_{ij}\ne0\). An output stage has path length zero; if none is reachable take \(\ell_i=\infty\). Define its refinement demand by
\[
                      d_i=\max(0,H-\ell_i),
\]
with demand zero at infinite path length.

**Theorem.** There is a lower triangular tableau \((\widetilde A,\widetilde b)\), all of whose diagonal entries equal \(\gamma\), with no more than
\[
                           1+\sum_i d_i\ \le\ 1+Hs
\tag{1}
\]
stages, whose raw elementary weights agree with those of \((A,b)\) for **every tree of height at most H**, without any bound on its number of vertices. Every new off-diagonal dependency path has length at most H. The construction uses only additions and multiplications in R. In particular it gives an explicit lift when \(\gamma=0\), or a strict SDIRK lift when \(\gamma\ne0\), even if that scalar is a nonunit or a zero divisor. No analytic implicit-solver assertion over rings is involved.

Here is the construction. Make just one base stage 0, with diagonal \(\gamma\) and no other entries. Regard all conceptual pairs \((i,0)\) as this same stage. In layers \(k=1,\ldots,H\), create a stage \((i,k)\) only when \(d_i\ge k\). Its diagonal is \(\gamma\); its strictly earlier coefficients form the row
\[
           \sum_j a_{ij}\,\mathbf e_{(j,k-1)}^\top
                           -\gamma\,\mathbf e_{(i,k-1)}^\top .
\tag{2}
\]
Terms with zero coefficient may be omitted. Every required previous-layer stage exists: if \(a_{ij}\ne0\) and \(d_i\ge k\), then \(\ell_j\le \ell_i+1\), so \(d_j\ge k-1\). At level zero all references share the base stage. The negative diagonal compensation in (2) is a strict predecessor entry, never a change to the new diagonal. The original matrix may even have cycles, since **all** its taps are taken from the previous layer. Give output weight \(b_i\) to \((i,H)\) for each nonzero \(b_i\), with zero weights on the other stages. When H is zero sum all weights on the base.

To prove replication, simultaneously assert
\[
     \Phi_t(\widetilde A)_{(i,k)}=\Phi_t(A)_i
         \qquad(\operatorname{ht}(t)\le k,\ d_i\ge k).
\tag{3}
\]
Induct on tree height, simultaneously for every available layer above that height. The leaf is constant one, including at layer zero. For a nonleaf tree of height \(h\le k\), each child u has height at most \(h-1\). The induction hypothesis covers the current layer for u and all required previous-layer profiles. Applying the new row to this child column gives
\[
 \begin{aligned}
 (\widetilde A\Phi_u(\widetilde A))_{(i,k)}
 &=\gamma\Phi_u(A)_i+
          \sum_j a_{ij}\Phi_u(A)_j-\gamma\Phi_u(A)_i\\
 &=(A\Phi_u(A))_i .
 \end{aligned}
\]
The two compensation terms cancel exactly. Multiplying these identities over the root child occurrences proves (3), including arbitrarily many repeated branches. There is no circular stage induction from the new diagonal: only strictly smaller tree height is used. The output weights now give the desired equality. The number of created pairs proves (1); all strict edges decrease the layer.

A finite grade bound p is covered by H=p−1, because a tree of order at most p has height at most p−1. To preserve every signed principal defect of an order-p source, or its exact order p including a failure at grade p+1, take H=p. These are equalities of raw weights, so denominator-cleared order conditions transfer over any ring even when factorials are nonunits.

## 2. Sharing additional stages and preserving useful structure

The construction's single base stage is not the only possible sharing.

Two already constructed stages with the same diagonal and exactly the same strict coefficient row to preceding stages have identical weight entries for **all** trees. This follows by structural induction: their diagonal terms apply to proper child profiles at their own stages, which already agree, and their strict taps are identical. Thus these stages may be represented by the earliest one. Apply this rule while building the layers: first aggregate each row (2) by the already shared predecessor stage indices and discard zero entries, then reuse an earlier stage if its strict row is identical. Otherwise append the new common-diagonal stage. Equality with the earlier strict row implies the candidate has no nonzero coefficient to that representative itself, since the earlier row has no such strict entry. Hence the reuse cannot introduce a non-triangular off-diagonal dependency.

The resulting output weights are sums of the weights assigned to the represented stages. Formula (3) still holds for each conceptual pair, since its aggregated row is exactly the row of its representative. The stage count is at most (1), often much smaller. In the first layer the entire strict coefficient row is just \((c_i-\gamma)\mathbf e_0^\top\), where \(c=A\mathbf1\). Thus the first-layer stages can be shared by equal original clocks, and a clock equal to \(\gamma\) can reuse the base itself.

For every conceptual pair with \(k\ge1\) the row sum is exactly \(c_i\), since the added \(\gamma\) and subtracted \(\gamma\) cancel. The base clock is \(\gamma\). Hence nonnegative original abscissae remain nonnegative in an ordered ring if \(\gamma\ge0\). Nonnegative original output weights also remain nonnegative (new unused weights are zero); this is not a claim of strictly positive weights or nonnegative strict entries. If the original row i contains r nonzero entries, (2) needs at most r+1 strict taps, and if \(a_{ii}=\gamma\) it needs at most the number of its original nonzero off-diagonal entries. Aggregation and sharing can only reduce those counts.

The construction also works for an independent-clock tableau and the usual state-root colored trees with terminal time leaves. Give \((i,k)\), \(k\ge1\), its original clock \(\widehat c_i\); give the base any independent clock. When reusing stages additionally require equality of their independent clock. The root's time-leaf factors are then exact for all trees of height at least one, and the state-child factors have precisely the induction used in (3). At height zero only the leaf occurs. Thus the colored replication holds through the same overall edge-height H, without assuming internal clock consistency. For consistent clocks no separate clock adjustment is needed.

## 3. Sharpness of the one-stage bound and relation to existing results

There is a sharp stage lower bound already for a one-stage source \(A=(a)\), \(b=(1)\). Suppose \(H\ge1\) and \((a-\gamma)^H\ne0\) in R. Any common-diagonal triangular lift matching height at most H must pay all the chain raw weights
\[
                   \widetilde b^\top\widetilde A^j\mathbf1=a^j
                                 \quad(0\le j\le H).
\]
Writing \(S=\widetilde A-\gamma I\), the binomial identity yields
\[
                  \widetilde b^\top S^H\mathbf1=(a-\gamma)^H\ne0.
\]
A strictly triangular matrix with at most H stages has \(S^H=0\), a contradiction. Moreover a nonzero term in this weighted power supplies a strict dependency path of length H, so the depth is also at least H. The construction in Section 1 has H+1 stages and depth at most H, reaching both bounds. This includes lifting the forward Euler stage to any prescribed nonzero nonnilpotent diagonal (taking \(a=0\)), or lifting a one-stage implicit method to an explicit tableau (taking \(\gamma=0\)). The nonzero power guard cannot simply be dropped in a ring with nilpotents.

For an explicit original matrix, an alternative is to process original stages in their triangular order and let each new correction stage use the **final** lifted versions of its strict predecessors, while refining its own previous version as in (2). H refinements per original stage and one shared initial stage work by the same smaller-height cancellation. That construction gives the bound \(1+Hs\); the layerwise form here replaces each such tap by the immediately previous refinement layer, which is sufficient, permits arbitrary original matrices, and enables the demand and row sharing above.

This is distinct from the existing order-only construction with a prescribed common diagonal, which needs only the paid factorial units and has the smaller generic upper bound \(p(p+3)/2\) for exact order p. It is also distinct from constructing a universal fixed library for arbitrary independent finite tree target assignments: here the source matrix and its raw profile are given, and the lift depends on that source. In exchange, no inverse is required, the stage count grows at most linearly in s and H, and the matched tree set includes every order at each bounded height. The common-diagonal height cutoff for comparing already given tableaux remains separate; because the source need not share the prescribed diagonal, bounded-height replication here need not imply equality at all heights.

## 4. Exact replay

Run `node verify.js`; the expected exact JSON receipt is included. Across 29 rational and finite-ring cases the demand-pruned and row-shared lift passed 22,667 eligible conceptual-stage and 4,502 output-coordinate checks. Of these, 19,473 concern trees of order **higher** than the ordinary cutoff (H+1) but within the claimed height. The tests include large-branching examples, full cyclic source matrices, inactive source stages, zero output, height zero, several composite residue rings with nonunit nonzero common diagonal, and both consistent and independent colored clocks. All 251 clock checks and 39 one-stage sharpness checks passed.

Examples of the actual stage savings, without changing the matched profile:
- The order-four RK4 source, at height four with common diagonal 1, uses 15 stages instead of the unpruned bound 17.
- A partially live cyclic five-stage source at height five uses 11 stages (unpruned 26, demand-only 13).
- A sixteen-stage one-output chain at height six uses seven stages (unpruned 97, demand-only 22).
- A three-stage cyclic source over the field Z/3Z at height five uses six stages (unpruned 16, demand-only 15).

These are source-profile replication counts, not minimum ordinary-order constructions. All checks use exact ring operations, not Lean-native proofs or numerical ODE solves.
