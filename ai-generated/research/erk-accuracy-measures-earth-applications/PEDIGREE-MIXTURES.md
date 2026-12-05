# Convex mixtures from unrelated published tableaux at a fixed full stability polynomial

**Purpose.** Our ten published order-five formulas happened to be ranked identically by the principal chain defect and by the maximum relative order-six tree defect. A previous one-family matched experiment broke this coincidence. Can one also break it using bounded combinations of established formula families? Yes. This is a controlled intervention, not 19 newly published methods or a low-stage construction.

Let Ψᵢ be the one-step updates of order-five explicit RK formulas. For nonnegative λᵢ summing to one, Σ λᵢ Ψᵢ is an actual explicit RK update: run all parents in parallel with block-diagonal A and multiply each block's output weights by λᵢ. Each elementary weight, the scalar stability polynomial, and the exact-arithmetic one-step output are the corresponding convex combinations. In particular all order-five conditions persist. Inputs include Butcher 5, Cash–Karp 5, Fehlberg 5, Dormand–Prince 5, the two Higham–Hall order-five variants, and DVERK 65's fifth-order formula. These seven published parents have entire stability polynomials P₅+αᵢ z⁶. Their individual tableaux and source tracings are in the [high-order trajectory packet](../erk-accuracy-measures-high-order-trajectory/).

With R=P₅+αz⁶ fixed, take every pair with αᵢ<α<αⱼ and the **unique** convex combination enforcing the target; include an original parent if already at the target. This leaves 10 formulas at α=1/720 and 9 at α=1/800 (Cash–Karp's R). All are proven by exact rational replay to be order five, not order six, and to share their target's *entire* stability polynomial. Their physical representations fit one fixed 47-stage block matrix. No parent coefficient is amplified, and the sum of absolute output weights cannot exceed the worst parent's. This does not assert nonnegative output-stage weights, good conditioning, or minimum stages.

**Exact dimension result.** At either target, the affine hull of the resulting order-six vectors of 20 relative rooted-tree discrepancies has dimension **five**. The upper bound is seven block weights minus two independent linear constraints. For a lower bound the script forms all discrepancy differences from “Butcher 5 + Dormand–Prince 5.” On the five indicated coordinate columns the determinants are 947/9354873262500000 at 1/720 and 25569/64675667000000000 at 1/800, nonzero already modulo 101 (53 and 3 respectively). Hence the convex hull of all admissible block weights maps to a five-dimensional affine polytope, not just a curve. Generic points in that polytope are exactly fifth order. The five tree encodings (a tuple of children with the empty tuple as leaf) and exact rational mixture fractions are emitted by the script. This is algebraic expressiveness at fixed R and bounded stage count. It does not say five directions are equally important on real problems.

**Numerical test.** On the same 16 Earth and 48 other independent-source application configurations as the pooled Earth analysis, evaluate the exact-arithmetic one-step updates at two states and two meshes. Weighted output mixing agrees with direct block-tableau stepping to 198-bit scaled precision at the three designated independent checks. The complete full-RK outputs agree across all mixtures on four autonomous affine cases, as required: surface/deep heat exchange, river oxygen sag, RothC, and the Ornstein–Uhlenbeck moment evolution. These furnish no ranking among the mixtures and are excluded from the comparison.

For the 60 remaining cases, compare only two candidates with **no common source constructor family**; the two Higham–Hall variants count as one family. Give equal weight to distinct pairs of constructor pedigrees, then to nested source→domain→subtype→structure. The number of feasible pedigree-pair comparisons is only 12 per target. The repeats/ODEs estimate how rankings transfer across equations, not how many independent constructor families exist.

| Fixed z⁶ coefficient | Per-model max/min local error ratio (10th / 50th / 90th percentiles) | Relative max, correct ordering | Conventional symmetry-normalized ℓ2 | Chain alone |
|---|---:|---:|---:|---:|
| 1/720 | 2.04 / 5.56 / 17.46 | .638 | .546 | .500 (all predicted ties) |
| 1/800 | 1.20 / 3.03 / 8.04 | .551 | .570 | .500 (all predicted ties) |

Relative-max leave-whole-domain results: .622–.651 and .542–.566 respectively. At 1/720 removing either of the two parents on the positive side leaves **no disjoint-pedigree pairs**, not a favorable robustness result. On deletions with any usable comparison, .594–.684 at 1/720; at 1/800 the range is .503–.610. In one block the relative maximum gives useful improvement over guessing; in the other the conventional norm is slightly better. Neither approaches its unconstrained regular-panel ordering accuracy. This negative finding matters for selector design: practical coefficients and identical linear behavior do not imply identifiable nonlinear accuracy from one principal norm.

Replay alongside `earth_atlas.py` with gmpy2, NumPy, SciPy, and SymPy:

```sh
OPENBLAS_NUM_THREADS=1 python pedigree_mixtures.py \
  --tables-dir ../erk-accuracy-measures-high-order-trajectory \
  --atlas-dir ../erk-accuracy-measures-application-atlas --workers 3 \
  --output /tmp/pedigree-results.json
```

The optional `--write-observations /tmp/pedigree-observations.json.gz` writes the positive finite-step errors for each model, state, mesh, target and method; the script regenerates these rather than duplicating them on main.
