# Exact univariate diagonal top-coefficient pilot (not Lean-native)

At the selected finite orientation (u=559) in characteristic 1031,
the previously published fixed-degree tag evaluator reads the raw omitted
ordinary-row determinant at opposite-degree cap 348. This new replay
keeps the diagonal formal, without reducing at the earlier clock-leading
polynomial L. It computes only the univariate top coefficient, not the
dense two-variable incidence or any diagonal resultant.

The full diagonal polynomial H has degree 522, first nonzero
coefficient at degree 91 and leading coefficient 485. Its four raw clock
cofactor top polynomials have respective degrees 27, 28, 28, 29.
The direct scalar specialization controls at 0,1,2,100,1030 agree with
Horner evaluation. In particular H(1)=409. Dividing H by the earlier
degree-42 L gives exactly the previously recorded remainder. The earlier
Bézout pair for (L, remainder) yields an exact full identity A*L+B*H=1
over F1031; both sides are independently recomputed coefficientwise.

Only new H and cofactor coefficient lists and compact witness hashes
are stored. The public prior receipt supplies L, the remainder and its
Bézout pair; the full quotient and full-degree Bézout lists can be
regenerated on demand, with no copied inputs:

```sh
python -B full.py --repo "$REPO"
python -B full.py --repo "$REPO" --witnesses
```

Compare the first stdout with receipt.json and verify SHA256SUMS.
The replay uses no external packages or network. These are exact
finite polynomial arithmetic claims only: the actual Lean expression,
diagonal degree cap, coefficient map, and valuation transfer remain
separate native proof obligations.
