# At a root of the seventh shifted tall moment, width ten requires eight strict edges

Let A be lower triangular with common diagonal g, let b be the actual output weights, and assume ordinary order at least eight over a field of characteristic zero. Suppose there are at most ten physical stages. Put N=A−gI, c=A1, C=diag(c), and define

```
L(g)=1−56g+1176g²−11760g³+58800g⁴−141120g⁵+141120g⁶−40320g⁷
    =40320 bᵀN⁷1.
```

**If L(g)=0, an actual path of at least eight strictly increasing nonzero entries of A reaches a nonzero individual output.** Equivalently, at active depth exactly seven and width at most ten, the paid seven-hop sum cannot cancel. This does not assume positivity of path weights, nonzero sums on subpaths, or a particular defect chart. Seven positive real diagonals are singled out: exactly one is in each of `(47,48)`, `(70,71)`, `(106,107)`, `(169,170)`, `(298,299)`, `(639,640)`, `(2169,2170)` divided by 1000. Signs at the endpoints differ; the seven disjoint intervals exhaust the degree-seven polynomial. A real candidate at one of those exact algebraic diagonals can still have depth eight or nine; at other diagonals depth seven remains open. **The unrestricted real order-eight stage interval stays 10–11.**

## Scalar prerequisites already paid by ordinary order

Use [the actual native scalar family](../sdirk-eight-native-active-depth-scalar-families/README.md) and [the two original-field polynomial units](../sdirk-eight-native-active-depth-graph-diagnostic/README.md). Write `λ_j=bᵀN^j1`. At `L=0`, `λ₆≠0`. Set `a_r=g+r(1−2g)/6`. For `0≤r≤6` the paid scalar `bᵀN^(6−r) C N^r1` equals `a_r λ₆`. For `0<q<t<6` the paid scalar

```
K(q,t)=bᵀN^(6−t) (C−a_t I) N^(t−q−1) (C−a_q I) N^q 1
```

is nonzero: `36·40320 K(q,t)=q(6−t)P(g)` at `L=0`, with `P(g)≠0` by the original Bézout identity. The location of both marks matters, including when they act on the same physical vertex. No division by λ₇ or any clock difference is used.

## Left and right filtering on a true seven-edge graph

Suppose there is no eight-hop output path. The [unrestricted native seven-edge theorem](../sdirk-eight-native-active-depth-endpoint/README.md) gives a seven-hop path. Take all ancestors of individual nonzero outputs, allowing a weighted stage as its own ancestor. A predecessor of any active stage by a nonzero strict edge is itself active, so inactive stages cannot contribute to the reads. Give each active vertex its longest incoming height. Then the eight levels `0,…,7` are nonempty, and every actual nonzero edge strictly increases level; an edge need not go to the *next* level. An outgoing edge from an active vertex to an inactive one does not affect any read. With at most ten active stages there are at most two nonsingleton levels. Choose four interior singleton levels `1≤a<b<c<d≤6`, with their actual clocks denoted `x_a,x_b,x_c,x_d`. In the rest of the proof lower-case letters a,b,c,d denote **levels**, whereas `bᵀ` always denotes the actual output row.

At a singleton level k, let `u_k=(N^k1)_{i(k)}`, `v_k=(bᵀN^(7−k))_{i(k)}`. The right column is zero below k; the left read is zero above k. The latter follows by starting with a row supported at levels at most 7 and applying an N: only predecessors at levels at most 6 can remain. The former follows in the other direction from strictly increasing edges. These support statements hold even if a term starts above 0 or ends below 7. The scalar pairs factor through the one index `i(k)`. In particular `λ₇=v_k u_k`.

More generally replace an earlier (column-side) hop slot q by `C−x_q I` at a singleton level `q<k`; if the column was zero below q, it is now zero through q. A later (row-side) mark at singleton level `t>k` replaces hop slot `t−1` by `C−x_t I`: it takes a row zero above t to one zero down through t. Slots are numbered `0,…,6`, with slot 0 acting first on the input. Any two replacements on the *same side* preserve that side's support at the cut. Every resulting word still costs seven operators, hence is paid at ordinary order eight.

## Two boundary singles force their neighboring cut factors

At cut c, if `v_c=0` then every earlier-only marked read vanishes. Single earlier marks at a and b and the nonzero λ₆ force `x_a=a_a`, `x_b=a_b`. Marking both earlier slots gives precisely `K(a,b)`, which is nonzero. Thus `v_c≠0`. At cut b, if `u_b=0`, the single later marks at c,d force `x_c=a_(c−1)`, `x_d=a_(d−1)`. Marking both gives precisely `K(c−1,d−1)≠0`. Thus `u_b≠0`. Each double-mark gate has its two true indices in 1,…,5.

Since `λ₇=0`, factorization now gives `v_b=0` and `u_c=0`. A single earlier mark at a through b therefore vanishes, so `x_a=a_a`. A single later mark at d through c vanishes, so `x_d=a_(d−1)`. We do **not** assign clocks to either middle level b,c or require that either is zero.

## The middle transfer can genuinely cancel, but then the exterior word also cancels

Put `T=(N^(c−b))_{i(c),i(b)}`. Every component of `N^b1` strictly above level b needs at least c−b upward steps to enter strictly above level c; it cannot contribute at `i(c)`. There is only one stage at level b, hence `u_c=T u_b`. As `u_c=0` and `u_b≠0`, the *sum* T is zero. **No individual middle product is assumed zero.** The analogous backward equation is `v_b=v_c T`.

Replace only slot a and slot d−1. Their marks still filter the right column to levels at least b and the left row to levels at most c. Every contributing term passes through both singleton indices and the **unmodified** c−b middle hops. Its complete scalar is therefore `v'_c T u'_b=0`. Expanding the same literal word and substituting the two already forced exterior clocks gives

```
bᵀN^(7−d) (C−a_(d−1) I) N^(d−a−2) (C−a_a I) N^a1 = K(a,d−1) ≠ 0.
```

Here `1≤a<d−1≤5`, including adjacent-middle layouts. This contradiction is valid even when arbitrarily many individually nonzero middle paths cancel. It excludes all geometries without relying on a surviving representative path.

## Replays and scope

`python3 -Bu certify.py` independently rebuilds the true single and double marks in the rational two-variable monomial model, the complete original-field gcds and real sign brackets. It checks every applicable role on all 45 ordered nonempty level profiles of width 8–10, including 225 ways to select four interior singleton levels. `python3 -Bu direct.py` instead enumerates literal increasing physical paths, derives the clocks from the true row sums of each synthetic strictly triangular test matrix plus its diagonal, and cross-checks the split factorization on bounded row/column filters. It deliberately forces a middle cancellation in a second run: 25 fixtures keep actual nonzero seven-hop path products after their aggregate T vanishes. The fixtures test the graph identities only, not order-eight attainment or the universal proof.

The [stock Init module](../../lean/RKCert/ReviewedNative/SDIRK8TallRootDepthEight.lean) certifies the 45/225 finite placements, three double-mark index ranges and the seven strict rational sign brackets. `python3 -Bu stock.py LEAN EMPTY_DIRECTORY` builds the module and its separate public consumer. The cost-seven scalar identities themselves are already native from ordinary `HasOrder` in the preceding packets. The new two-cut middle-transfer and the strengthened path theorem in **this** packet are mathematical proofs, not an end-to-end native port.
